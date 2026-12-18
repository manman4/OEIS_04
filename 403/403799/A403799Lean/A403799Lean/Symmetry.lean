import A403799Lean.Definitions

/-! Relabelling and the logical contract for searches modulo isomorphism. -/
namespace A403799
open Finset
variable {n k : ℕ}

def rename (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin k)) (c : Coloring n k) :
    Coloring n k := fun e => q (c (e.image p))

theorem valid_rename (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin k))
    {c : Coloring n k} (hc : Valid c) : Valid (rename p q c) := by
  intro s hs
  have eq : (edges s).image (fun e => e.image p) = edges (s.image p) := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      obtain ⟨sub,h⟩ := mem_powersetCard.mp ha
      exact mem_powersetCard.mpr ⟨image_mono p sub, (card_image_of_injective _ p.injective).trans h⟩
    · have inj : Function.Injective (fun e : Finset (Fin n) => e.image p) := by
        intro a b h
        ext x
        have := congrArg (fun t : Finset (Fin n) => p x ∈ t) h
        simpa [mem_image_of_injective _ p.injective] using this
      rw [card_image_of_injective _ inj]
      simp [edges,card_powersetCard,card_image_of_injective _ p.injective]
  have a := hc (s.image p) ((card_image_of_injective _ p.injective).trans hs)
  rw [← eq,image_image] at a
  change 5 ≤ ((edges s).image (q ∘ (fun e => c (e.image p)))).card
  rw [← image_image,card_image_of_injective _ q.injective]
  exact a

theorem representatives {X : Type} (R : X → X → Prop) (S : Finset X)
    (P : X → Prop) (exhaustive : ∀ x, ∃ y ∈ S, R x y)
    (preserved : ∀ x y, R x y → P x → P y)
    (checked : ∀ y ∈ S, ¬ P y) : ∀ x, ¬ P x := by
  intro x hx
  obtain ⟨y,hy,h⟩ := exhaustive x
  exact checked y hy (preserved x y h hx)

/-- Deduplication may keep any preimage of a key, provided collisions
preserve the property. -/
theorem keep_key {X K : Type} (key : X → K) (P : X → Prop)
    (safe : ∀ x y, key x = key y → P x → P y) (s t : Finset X)
    (keys : ∀ x ∈ s, ∃ y ∈ t, key x = key y)
    (h : ∀ y ∈ t, ¬ P y) : ∀ x ∈ s, ¬ P x := by
  intro x hx p
  obtain ⟨y,hy,e⟩ := keys x hx
  exact h y hy (safe x y e p)
end A403799
