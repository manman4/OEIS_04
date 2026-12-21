import A401266Lean.FullSeven

/-! If at most two blocks occur on any seven or fewer points, a block meets
at most one other block. Cover all blocks meeting it with a single point,
then repeat on the points outside it. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H) {S : Points}
include h

theorem only_neighbor (small : ∀ T ⊆ S, T.card ≤ 7 → (restrict H T).card ≤ 2)
    {p q r : Points} (hp : p ∈ restrict H S) (hq : q ∈ restrict H S)
    (hr : r ∈ restrict H S) (hn : q ≠ p) (hm : r ≠ p)
    (h1 : ¬ Disjoint p q) (h2 : ¬ Disjoint p r) : q = r := by
  by_contra he
  have g := h.restrictTo S
  have hc := card_union_add_card_inter p q
  have hd := card_union_add_card_inter (p ∪ q) r
  have h3 : ¬ Disjoint (p ∪ q) r := fun h' => h2 (h'.mono_left subset_union_left)
  rw [disjoint_iff_inter_eq_empty,← card_eq_zero] at h1 h3
  rw [g.triple _ hp,g.triple _ hq] at hc
  rw [g.triple _ hr] at hd
  let A := p ∪ q ∪ r
  have cap := small A (union_subset (union_subset (g.inside _ hp) (g.inside _ hq))
    (g.inside _ hr)) (by unfold A; omega)
  have sub : ({p,q,r} : Family) ⊆ restrict H A :=
    insert_subset (mem_restrict.mpr ⟨(mem_restrict.mp hp).1,subset_union_left.trans subset_union_left⟩)
      (insert_subset (mem_restrict.mpr ⟨(mem_restrict.mp hq).1,subset_union_right.trans subset_union_left⟩)
        (singleton_subset_iff.mpr (mem_restrict.mpr ⟨(mem_restrict.mp hr).1,subset_union_right⟩)))
  have := (card_le_card sub).trans cap
  simp [hn.symm,hm.symm,he] at this

theorem sparse_cover (small : ∀ T ⊆ S, T.card ≤ 7 → (restrict H T).card ≤ 2) :
    ∃ C : Points, 3 * C.card ≤ S.card ∧ Covers (restrict H S) C := by
  induction n : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases em : (restrict H S).Nonempty
    · obtain ⟨p,hp⟩ := em
      obtain ⟨he,hs⟩ := mem_restrict.mp hp
      have hc := h.triple _ he
      have point : ∃ z ∈ p, ∀ q ∈ restrict H S, ¬ Disjoint p q → z ∈ q := by
        by_cases hm : ∃ q ∈ restrict H S, q ≠ p ∧ ¬ Disjoint p q
        · obtain ⟨q,hq,hn,hd⟩ := hm
          obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hd
          refine ⟨z,hz,?_⟩
          intro r hr hpr
          by_cases eq : r = p
          · rwa [eq]
          rwa [← h.only_neighbor small hp hq hr hn eq hd hpr]
        · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < p.card by omega)
          refine ⟨z,hz,?_⟩
          intro q hq hd
          have eq : q = p := by by_contra hn; exact hm ⟨q,hq,hn,hd⟩
          rwa [eq]
      obtain ⟨z,hz,hall⟩ := point
      have sz := card_sdiff_of_subset hs
      have le := card_le_card hs
      obtain ⟨C,hl,cover⟩ := ih (S \ p).card (by omega) (S := S \ p)
        (fun T ht => small T (ht.trans sdiff_subset)) rfl
      refine ⟨insert z C,?_,?_⟩
      · have := card_insert_le z C
        omega
      intro q hq
      by_cases hd : Disjoint p q
      · obtain ⟨hq',sub⟩ := mem_restrict.mp hq
        obtain ⟨w,hw,hm⟩ := cover q (mem_restrict.mpr ⟨hq',fun y hy =>
          mem_sdiff.mpr ⟨sub hy,disjoint_left.mp hd.symm hy⟩⟩)
        exact ⟨w,hw,mem_insert_of_mem hm⟩
      exact ⟨z,hall q hq hd,mem_insert_self _ _⟩
    exact ⟨∅,by simp,fun q hq => (em ⟨q,hq⟩).elim⟩

theorem not81 (hv : V.card = 23) (ha : alpha V H ≤ 8) (hb : Min17 V H)
    (hc : H.card = 81) : False := by
  have := h.full_count hv
  obtain ⟨S,hs,he⟩ := exists_subset_card_eq (show 13 ≤ (fullPoints V H).card by omega)
  obtain ⟨C,hl,hcov⟩ := h.sparse_cover (S := S) (by
    intro T ht h7
    have := h.small_full_set hv hb (by omega) (ht.trans hs) h7
    omega)
  have := (h.restrictTo S).cover_lower hcov
  have := (alpha_restrict_le (full_sub hs)).trans ha
  omega

end System

end A401266Lean
