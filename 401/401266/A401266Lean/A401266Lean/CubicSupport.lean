import A401266Lean.SwapEquality

/-! The six exchanges use at least three distinct outside points.
The complement of the active support is too small to support degree two. -/

namespace A401266Lean.CubicModel
open Finset
open scoped Classical

variable {S T U Q : Points} {D B : Family} {d w u v : ℕ}

variable (h : CubicModel S D B)
include h

theorem support_size : 8 ≤ (support S D B).card := by
  obtain ⟨T,ht⟩ := h.active_nonempty
  have hb := (mem_active.mp ht).1
  let R := extensions S D T
  let W := R.biUnion (moves S D T)
  have hs (w : ℕ) (hw : w ∈ W) : w ∈ singles S D T := by
    obtain ⟨_,_,hm⟩ := mem_biUnion.mp hw
    exact (mem_moves.mp hm).1
  have six : (∑ d ∈ R, (moves S D T d).card) = 6 :=
    (h.output_count hb).symm.trans (h.totals ht).2.1
  have count : (∑ w ∈ W, (partners S D T w).card) = 6 := by
    unfold partners
    simp only [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    simp only [← sum_filter,← card_eq_sum_ones]
    refine Eq.trans (sum_congr (s₂ := R) rfl ?_) six
    intro d hd
    have eq : W.filter (fun w => w ∈ moves S D T d) = moves S D T d := by
      ext w
      rw [mem_filter]
      exact and_iff_right_of_imp fun hw => mem_biUnion.mpr ⟨_,hd,hw⟩
    rw [eq]
  have h3 : 3 ≤ W.card := by
    have he := sum_le_sum (s:=W) (fun w hw => h.at_most_two hb (hs w hw))
    rw [count,sum_const_nat (m:=2) (fun _ _ => rfl)] at he
    omega
  have involved (d w : ℕ) (hd : d ∈ R) (hw : w ∈ moves S D T d) :
      d ∈ support S D B ∧ w ∈ support S D B := by
    have p := h.result_spec hb hd hw
    obtain ⟨t,_,eq⟩ := p.form
    have sub : result S D B T d w ⊆ support S D B :=
      fun _ hm => mem_biUnion.mpr ⟨_,p.activeBlock,hm⟩
    rw [eq] at sub
    exact ⟨sub (by simp),sub (by simp)⟩
  have h23 : R.card = 2 ∨ R.card = 3 := h.extension_cases ht
  have sr : R ⊆ support S D B := by
    intro d hd
    have hm : (moves S D T d).card + R.card = 5 := (h.totals ht).2.2.1 _ hd
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (moves S D T d).card by omega)
    exact (involved d w hd hw).1
  have sw : W ⊆ support S D B := by
    intro w hw
    obtain ⟨d,hd,hm⟩ := mem_biUnion.mp hw
    exact (involved d w hd hm).2
  have st : T ⊆ support S D B := fun _ hm => mem_biUnion.mpr ⟨_,ht,hm⟩
  have dis : Disjoint R W := disjoint_left.mpr fun w hr hw => not_extension (hs w hw) hr
  have dt : Disjoint T (R ∪ W) := by
    apply disjoint_left.mpr
    intro w hw hm
    rcases mem_union.mp hm with hr|hw'
    · exact (mem_extensions.mp hr).2.1 hw
    · exact (mem_sdiff.mp (mem_singles.mp (hs w hw')).1).2 hw
  have le := card_le_card (union_subset st (union_subset sr sw))
  rw [card_union_of_disjoint dt,card_union_of_disjoint dis,h.sys.triple _ hb] at le
  omega

theorem full : support S D B = S := by
  refine Subset.antisymm h.support_sub ?_
  intro y hy
  by_contra hn
  let L := S \ support S D B
  have he : (restrict B L).filter (fun U => y ∈ U) = B.filter (fun U => y ∈ U) := by
    ext U
    rw [mem_filter,mem_filter,mem_restrict]
    refine ⟨fun h' => ⟨h'.1.1,h'.2⟩,?_⟩
    rintro ⟨hb,hU⟩
    refine ⟨⟨hb,fun u hu => mem_sdiff.mpr ⟨h.sys.inside _ hb hu,fun hs => hn ?_⟩⟩,hU⟩
    exact mem_biUnion.mpr ⟨_,h.support_closed hb hs hu,hU⟩
  have hd := (h.sys.restrictTo L).degree_bound (mem_sdiff.mpr ⟨hy,hn⟩)
  change degree (restrict B L) y * 2 ≤ L.card - 1 at hd
  have hl : L.card ≤ 4 := by
    unfold L
    rw [card_sdiff_of_subset h.support_sub,h.size]
    have := h.support_size
    omega
  have hc := h.counts y hy
  unfold degree at hd hc
  rw [he] at hd
  omega

theorem regular_blocks (hy : u ∈ S) : degree B u = 3 := by
  rw [← h.full] at hy
  obtain ⟨T,ht,hu⟩ := mem_biUnion.mp hy
  exact (h.totals ht).2.2.2 _ hu

theorem all_active : active S D B = B := by
  apply Subset.antisymm (filter_subset _ _)
  intro U hu
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < U.card by rw [h.sys.triple _ hu]; decide)
  exact h.support_closed hu (h.full.symm ▸ h.sys.inside _ hu hy) hy

end A401266Lean.CubicModel
