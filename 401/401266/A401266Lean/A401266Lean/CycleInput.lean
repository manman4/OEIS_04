import A401266Lean.PairSteps

/-! Finite test 3 is a hypothesis about eight rows and a labelled matching or triangle leave. It makes no assumption about the ambient system. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

structure CycleData (T : Points) (B : Family) (S : Points) (G : Family)
    (r : ℕ → Family) (l : Rows15.Labels) : Prop where
  points : S.card = 8
  outside : System S G
  shape : (B.card = 15 ∧ PairsOn S (unused G S) ∧ (unused G S).biUnion id = S) ∨
    (B.card = 16 ∧ TriangleLeave S G)
  sizes : ∀ x ∈ S, (r x).card = 4 + degree G x
  rows : Rows15.Checks T B S (paired (unused G S)) r l
  sym : ∀ x y z, l x y z → l y x z
  unique : ∀ x y z w, x ≠ y → l x y z → l x y w → z = w
  incident : ∀ x ∈ S, ∀ z ∈ T, ∀ y w, l x y z → l x w z → y = w

def TestThree : Prop :=
  ∀ T B, System T B → T.card = 15 → alpha T B ≤ 8 →
    ∀ S G r l, ¬ CycleData T B S G r l

theorem tag_swap {z : ℕ} (ht : tag H x y z) : tag H y x z := by
  unfold tag at *
  rwa [pair_comm y x]

theorem System.cycle_data (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (ha : alpha V H ≤ 8) (hb : Min17 V H) (hs : T ⊆ V) (ht : T.card = 15)
    (hq : deficient23 V H ⊆ T) (lim : (restrict H T).card ≤ 16) :
    CycleData T (restrict H T) (V \ T) (restrict H (V \ T)) (row H T) (tag H) := by
  have low := (h.fifteen_balance hv hc hs ht).2.2.2.2
  refine ⟨by rw [card_sdiff_of_subset hs,hv,ht],h.restrictTo _,?_,
    (h.inside_cycle_case hv hc hs ht hq).2,h.cycle_tests hv ha hs hq,
    fun _ _ _ => tag_swap,fun _ _ _ _ ne a b => h.tag_unique a b ne,?_⟩
  · rcases (show (restrict H T).card = 15 ∨ (restrict H T).card = 16 by omega) with e|e
    · obtain ⟨_,m,all,_⟩ := h.paired_rows hv hc hs ht hq e
      exact Or.inl ⟨e,m,all⟩
    · exact Or.inr ⟨e,h.sixteen_rows hv hc hb hs ht hq e⟩
  · intro x hx z hz y w a b
    have ne : z ≠ x := fun e => (mem_sdiff.mp hx).2 (e ▸ hz)
    have flip (u : ℕ) (t : tag H x u z) : tag H z x u := by
      unfold tag at *
      rw [insert_comm,pair_comm u x]
      exact t
    exact h.tag_unique (flip _ a) (flip _ b) ne

end A401266Lean
