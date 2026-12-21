import A401266Lean.TwoGroups

/-! With nine points after deletion the matching uses all six points of two groups. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace ThreeGroups
variable {S : Points} {K R : Family} (g : ThreeGroups S K R)
include g

theorem leftover (he : (reached K R).card = 2) :
    ∃ t ∈ K, t ∉ reached K R := by
  by_contra! hn
  have := card_le_card (show K ⊆ reached K R from fun _ ht => hn _ ht)
  rw [g.size,he] at this
  omega

theorem all_nine (hs : S.card = 9) : K.biUnion id = S := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨t,ht,hm⟩ := mem_biUnion.mp hz
    exact g.sys.inside _ ht hm
  rw [card_biUnion g.sep,sum_const_nat (f:=fun t : Points => (id t).card) (m:=3)
    (fun t ht => g.sys.triple t ht),g.size,hs]

theorem perfect_two (hs : S.card = 9) (he : (reached K R).card = 2) :
    ∃ A ∈ K, ∃ B ∈ K, A ≠ B ∧ reached K R = {A,B} ∧ R.biUnion id = A ∪ B ∧
      ∀ p ∈ R, (p ∩ A).Nonempty ∧ (p ∩ B).Nonempty := by
  obtain ⟨A,B,ne,eq⟩ := card_eq_two.mp he
  have ha := (mem_reached.mp (show A ∈ reached K R by rw [eq]; simp)).1
  have hb := (mem_reached.mp (show B ∈ reached K R by rw [eq]; simp)).1
  have sub : R.biUnion id ⊆ A ∪ B := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
    have hzs := (g.sub _ hp).1 hz
    rw [← g.all_nine hs] at hzs
    obtain ⟨t,ht,hm⟩ := mem_biUnion.mp hzs
    have hr : t ∈ reached K R := mem_reached.mpr ⟨ht,p,hp,z,mem_inter.mpr ⟨hz,hm⟩⟩
    rw [eq,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact mem_union_left _ hm
    · exact mem_union_right _ hm
  refine ⟨A,ha,B,hb,ne,eq,eq_of_subset_of_card_le sub ?_,?_⟩
  · rw [card_biUnion g.matching,sum_const_nat (f:=fun p : Points => (id p).card) (m:=2)
      (fun p hp => (g.sub _ hp).2),g.pairs,card_union_of_disjoint (show Disjoint A B from
        g.sep ha hb ne),g.sys.triple _ ha,g.sys.triple _ hb]
  · intro p hp
    obtain ⟨a,pa,na⟩ := not_subset.mp (g.cross _ hp A ha)
    obtain ⟨b,pb,nb⟩ := not_subset.mp (g.cross _ hp B hb)
    have ab (z : ℕ) (hz : z ∈ p) : z ∈ A ∨ z ∈ B :=
      mem_union.mp (sub (mem_biUnion.mpr ⟨p,hp,hz⟩))
    exact ⟨⟨b,mem_inter.mpr ⟨pb,(ab b pb).resolve_right nb⟩⟩,
      ⟨a,mem_inter.mpr ⟨pa,(ab a pa).resolve_left na⟩⟩⟩

end ThreeGroups

namespace System
variable (h : System V H)
include h

theorem missed_isolated (hs : ((restrict H (V.erase x)) : Set Points).PairwiseDisjoint id)
    (ht : T ∈ restrict H (V.erase x))
    (hm : T ∉ reached (restrict H (V.erase x)) (row H (V.erase x) x)) : Isolated H T := by
  refine ⟨(mem_restrict.mp ht).1,?_⟩
  intro U hu ne
  rcases h.block_or_pair x hu with hk|⟨p,hp,rfl⟩
  · exact hs ht hk ne.symm
  apply disjoint_left.mpr
  intro z hz hzp
  rcases mem_insert.mp hzp with rfl|hzz
  · exact notMem_erase _ _ ((mem_restrict.mp ht).2 hz)
  exact hm (mem_reached.mpr ⟨ht,p,hp,z,mem_inter.mpr ⟨hzz,hz⟩⟩)

theorem ten_structure (hv : V.card = 10) (ha : alpha V H ≤ 6) (hc : H.card = 6) :
    ∃ x ∈ V, degree H x = 3 ∧
    let K := restrict H (V.erase x)
    let R := row H (V.erase x) x
    ThreeGroups (V.erase x) K R ∧
      ∃ A ∈ K, ∃ B ∈ K, A ≠ B ∧ reached K R = {A,B} ∧ R.biUnion id = A ∪ B ∧
        (∀ p ∈ R, (p ∩ A).Nonempty ∧ (p ∩ B).Nonempty) ∧
        ∃ t ∈ K, t ∉ reached K R ∧ Isolated H t := by
  obtain ⟨x,hx,hd⟩ := h.ten_degree_three hv ha hc
  have g := h.three_groups (by omega) (by omega) hc hx hd
  have he := h.exactly_two (by omega) (by omega) hc hx hd
  obtain ⟨A,hA,B,hB,ne,eq,hu,hp⟩ := g.perfect_two (by rw [card_erase_of_mem hx,hv]) he
  obtain ⟨t,ht,nt⟩ := g.leftover he
  exact ⟨x,hx,hd,g,A,hA,B,hB,ne,eq,hu,hp,t,ht,nt,h.missed_isolated g.sep ht nt⟩

end System

end A401266Lean
