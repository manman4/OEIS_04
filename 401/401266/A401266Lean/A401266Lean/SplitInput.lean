import A401266Lean.CycleInput

/-! Finite test 4 is a hypothesis on a fifteen-point system and seven selected rows. No ambient triple family is needed to state it. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

structure SplitData (T : Points) (B : Family) (W : Points) (D : Family)
    (r l : ℕ → Family) : Prop where
  seven : W.card = 7
  pairs : PairsOn W D
  three : D.card = 3
  sizes : ∀ x ∈ W, (r x).card = 7
  single : ∀ x ∈ W, RowSearch.Feasible (unused B T) (targets T B 8) (r x)
  sep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → Disjoint (r x) (r y)
  shared : ∀ p ∈ D, ∃ z ∈ T, p ∈ l z ∧ ∀ x ∈ p, T \ (r x).biUnion id = {z}
  unique : ∀ p ∈ D, ∀ z ∈ T, ∀ w ∈ T, p ∈ l z → p ∈ l w → z = w
  minDegree : ∀ x ∈ T, 2 ≤ degree B x
  low : ∀ x ∈ T, degree B x = 2 → (∀ y ∈ T, degree B y = 2 → x = y) ∧
    ∀ s ∈ W, ∀ z ∈ T \ (r s).biUnion id, 4 ≤ degree B z
  seed : ∀ U ⊆ T, 2 ≤ (∑ x ∈ U, (degree B x - 3)) → ∃ p ∈ D, ∃ z ∈ U, p ∈ l z
  cover : ∀ J ⊆ W, tested15 D J → ∀ I ∈ targets T B (9 - J.card), covered15 r l D J I
  forced : ∀ J ⊆ W, ∀ I ⊆ W, forced15 T B r D J → forced15 T B r D I →
    J ≠ I → (J ∩ I).card ≤ 1

def TestFour : Prop :=
  ∀ T B, System T B → T.card = 15 → alpha T B ≤ 8 → B.card = 16 →
    ∀ W D r l, ¬ SplitData T B W D r l

theorem System.split_data (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (ha : alpha V H ≤ 8) (hs : T ⊆ V) (ht : T.card = 15)
    (hq : ¬ deficient23 V H ⊆ T) (lim : (restrict H T).card ≤ 16) :
    ∃ W D, SplitData T (restrict H T) W D (row H T) (row H (V \ T)) := by
  obtain ⟨D,W,g⟩ := h.seven_outside hv hc hs ht hq lim
  obtain ⟨lo,low⟩ := h.degree_filter hv hc hs ht hq lim
  refine ⟨W,D,g.seven,g.pairs,g.three,g.full,fun _ hx => h.link_feasible ha hs (g.sub hx),
    fun _ hx _ _ ne => h.rows_disjoint (mem_sdiff.mp (g.sub hx)).2 ne,g.label,?_,lo,?_,
    fun _ => h.seed_pair hv hc hs ht hq lim g,fun _ sj test _ => g.tests h hs ha sj test,
    fun _ sj _ si => g.forced_disjoint h hs ha sj si⟩
  · intro p _ z hz w _ pz pw
    by_contra ne
    exact disjoint_left.mp (h.rows_disjoint (fun he => (mem_sdiff.mp he).2 hz) ne) pz pw
  · intro x hx dx
    obtain ⟨_,uniq,rest⟩ := low x hx dx
    exact ⟨uniq,fun s hs => rest s (g.sub hs) (g.full s hs)⟩

end A401266Lean
