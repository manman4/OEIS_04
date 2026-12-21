import A401266Lean.Links

/-! Necessary matching and packing conditions for extensions of a restriction. -/

namespace A401266Lean
open Finset

variable {S T V : Points} {H : Family} {k : ℕ}

def unused (H : Family) (S : Points) : Family :=
  (S.powersetCard 2).filter fun p => ∀ e ∈ H, ¬ p ⊆ e

theorem System.unused_lower (h : System V H) (hs : S ⊆ V)
    (ht : T ⊆ S) (hf : Free H T) (hk : alpha V H ≤ T.card) :
    (V \ S).card ≤ (unused (restrict H S) T).card := by
  classical
  let rows := fun x => row H T x
  have hd : ((V \ S : Points) : Set ℕ).PairwiseDisjoint rows := by
    intro x hx y _ hne
    exact h.rows_disjoint (fun hxt => (mem_sdiff.mp hx).2 (ht hxt)) hne
  have hc : (V \ S).biUnion rows ⊆ unused (restrict H S) T := by
    intro p hp
    obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hpt,hp2,he⟩ := mem_row.mp hp
    have hpr := mem_row.mpr ⟨hpt.trans ht,hp2,he⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hpt,hp2⟩,
      (h.row_unused (mem_sdiff.mp hx).2 hpr).2⟩
  apply le_trans _ (card_le_card hc)
  have hones : (∑ _x ∈ V \ S, (1 : ℕ)) = (V \ S).card :=
    (sum_const_nat (m := 1) (fun _ _ => rfl)).trans (Nat.mul_one _)
  rw [card_biUnion hd, ← hones]
  apply sum_le_sum
  intro x hx
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hx
  obtain ⟨p,hp,_⟩ := h.row_hits (ht.trans hs) hv (fun hx => hn (ht hx)) Subset.rfl hf hk
  exact card_pos.mpr ⟨p,hp⟩

theorem System.one_point_bound (h : System V H) {x : ℕ}
    (hn : x ∉ S) (hb : alpha S (restrict H S) ≤ k) :
    alpha (insert x S) (restrict H (insert x S)) ≤ k ↔
      ∀ T ⊆ S, Free H T → T.card = k → ∃ p ∈ row H S x, p ⊆ T := by
  constructor
  · intro hh T ht hf he
    by_contra! hno
    have hm := h.free_insert ht |>.mpr ⟨hf,hno⟩
    have hsub := insert_subset_insert x ht
    have hl := (alpha_le.mp hh) _ hsub ((free_restrict hsub).mpr hm)
    rw [card_insert_of_notMem (fun hx => hn (ht hx)), he] at hl
    omega
  · intro hall
    refine alpha_le.mpr ?_
    intro U hu hf
    have hf' := (free_restrict hu).mp hf
    have hsub : U.erase x ⊆ S := fun y hy =>
      (mem_insert.mp (hu (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    have her := hf'.subset (erase_subset x U)
    have hm := alpha_le.mp hb _ hsub ((free_restrict hsub).mpr her)
    by_cases hxu : x ∈ U
    · by_contra! hk
      have he := card_erase_of_mem hxu
      obtain ⟨p,hp,hpt⟩ := hall _ hsub her (by omega)
      exact hf' _ (mem_row.mp hp).2.2 (insert_subset hxu (hpt.trans (erase_subset _ _)))
    · rwa [erase_eq_of_notMem hxu] at hm

theorem three_pairs (hc : CompleteOn H V)
    (hv : V.card = 19) (hs : S ⊆ V) (hf : Free H S) (h8 : S.card = 8) :
    ∃ x ∈ V \ S, 3 ≤ (row H S x).card := by
  by_contra! hn
  have hsub : S.powersetCard 2 ⊆ (V \ S).biUnion (row H S) := by
    intro p hp
    obtain ⟨hps,hp2⟩ := mem_powersetCard.mp hp
    obtain ⟨x,hx,he⟩ := hc p (mem_powersetCard.mpr ⟨hps.trans hs,hp2⟩)
    have hxS : x ∉ S := fun h' => hf _ he (insert_subset h' hps)
    exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨hx,hxS⟩,mem_row.mpr ⟨hps,hp2,he⟩⟩
  have ht : (S.powersetCard 2).card ≤ ∑ _x ∈ V \ S, (2 : ℕ) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    exact sum_le_sum fun x hx => Nat.le_of_lt_succ (hn x hx)
  rw [card_powersetCard,h8,sum_const_nat (m := 2) (fun _ _ => rfl),
    card_sdiff_of_subset hs,hv,h8] at ht
  exact (by decide : ¬ Nat.choose 8 2 ≤ (19-8)*2) ht

end A401266Lean
