import A401266Lean.SwapPoints

/-! An exchange replaces the unique neighbour u of w. The resulting
block must contain both new points and just one of the two retained points. -/

namespace A401266Lean.CubicModel
open Finset
open scoped Classical

variable {S T U Q : Points} {D B : Family} {d w u v : ℕ}

structure Swap (S : Points) (D B : Family) (T : Points) (d w : ℕ) (U : Points) : Prop where
  ext : d ∈ extensions S D T
  move : w ∈ moves S D T d
  activeBlock : U ∈ active S D B
  form : ∃ t ∈ T, U = {d,w,t}

variable (h : CubicModel S D B)
include h

theorem exchanged_free (hd : d ∈ extensions S D T)
    (hw : w ∈ moves S D T d) (hu : hits D T w = {u}) :
    Free D (insert w (insert d (T.erase u))) := by
  obtain ⟨hw,he⟩ := mem_moves.mp hw
  obtain ⟨hs,hn⟩ := mem_sdiff.mp (mem_singles.mp hw).1
  have wd : w ≠ d := fun e => not_extension hw (e.symm ▸ hd)
  apply Graph.extend_free h.graph hs ((mem_extensions.mp hd).2.2.subset
    (insert_subset_insert _ (erase_subset _ _)))
  intro a ha hm
  have ne : w ≠ a := by
    rintro rfl
    exact (mem_insert.mp ha).elim wd (fun h' => hn (mem_erase.mp h').2)
  have haw := (Graph.mem_adj.mp ((mem_insert.mp hm).resolve_left ne)).2
  rcases mem_insert.mp ha with rfl|ha
  · exact he haw
  have hhit := mem_hits.mpr ⟨(mem_erase.mp ha).2,haw⟩
  exact (mem_erase.mp ha).1 (mem_singleton.mp (hu ▸ hhit : a ∈ ({u} : Points)))

theorem swap_exists (ht : T ∈ B) (hd : d ∈ extensions S D T)
    (hw : w ∈ moves S D T d) : ∃ U, Swap S D B T d w U := by
  have hw' := (mem_moves.mp hw).1
  obtain ⟨u,hu⟩ := card_eq_one.mp (mem_singles.mp hw').2
  have hut := (mem_hits.mp (show u ∈ hits D T w by rw [hu]; simp)).1
  obtain ⟨ws,wt⟩ := mem_sdiff.mp (mem_singles.mp hw').1
  have wd : w ≠ d := fun e => not_extension hw' (e.symm ▸ hd)
  have ds := (mem_extensions.mp hd).1
  have dt := (mem_extensions.mp hd).2.1
  let W := insert w (insert d (T.erase u))
  have sw : W ⊆ S := insert_subset ws (insert_subset ds
    ((erase_subset _ _).trans (h.sys.inside _ ht)))
  have nw : w ∉ insert d (T.erase u) := by simp [wd,wt]
  have nd : d ∉ T.erase u := by simp [dt]
  have cw : W.card = 4 := by
    unfold W
    rw [card_insert_of_notMem nw,card_insert_of_notMem nd,card_erase_of_mem hut,h.sys.triple _ ht]
  have fw := h.exchanged_free hd hw hu
  obtain ⟨U,⟨hb,sub⟩,_⟩ := h.unique W sw cw fw
  have un : U ≠ T := by
    rintro rfl
    have := sub hut
    have uw : u ≠ w := fun e => wt (e ▸ hut)
    have ud : u ≠ d := fun e => dt (e ▸ hut)
    simp [W,uw,ud] at this
  have cap := h.sys.linear _ hb _ ht un
  have sub' : U ⊆ insert d (insert w (U ∩ T)) := by
    intro a ha
    rcases mem_insert.mp (sub ha) with aw|hm
    · exact mem_insert_of_mem (mem_insert.mpr (.inl aw))
    exact mem_insert.mpr ((mem_insert.mp hm).imp_right fun h' =>
      mem_insert_of_mem (mem_inter.mpr ⟨ha,(mem_erase.mp h').2⟩))
  have c3 := h.sys.triple _ hb
  have c1 : (U ∩ T).card = 1 := by
    have := card_le_card sub'
    have := card_insert_le d (insert w (U ∩ T))
    have := card_insert_le w (U ∩ T)
    omega
  obtain ⟨t,he⟩ := card_eq_one.mp c1
  have tt := (mem_inter.mp (show t ∈ U ∩ T by rw [he]; simp)).2
  rw [he] at sub'
  refine ⟨U,hd,hw,h.active_iff.mpr ⟨hb,W,sw,cw,fw,sub⟩,t,tt,
    eq_of_subset_of_card_le sub' ?_⟩
  rw [card_eq_three.mpr ⟨_,_,_,wd.symm,fun e => dt (e.symm ▸ tt),
    fun e => wt (e.symm ▸ tt),rfl⟩,c3]

end A401266Lean.CubicModel
