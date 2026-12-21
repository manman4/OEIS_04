import A401266Lean.FourLetters
import A401266Lean.Relabel

/-! The 24 simultaneous letter permutations act on the three point types. -/

namespace A401266Lean.FourLetters
open Finset

def letter (q : Quad) (x : ℕ) :=
  let (i,j,k,l) := q
  if x = 0 then i else if x = 1 then j else if x = 2 then k else l

def act (q : Quad) (x : ℕ) :=
  if x ∉ V then x
  else if x < 4 then letter q x
  else if x < 20 then edge (letter q ((x-4)/4)) (letter q (x%4))
  else arr (letter q ((x-20)/4)) (letter q (x%4))

def reorder (q p : Quad) : Quad :=
  let (i,j,k,l) := p
  (letter q i,letter q j,letter q k,letter q l)

theorem action_types : ∀ q ∈ orders, V.image (act q) = V ∧
    ∀ i ∈ I, act q i = letter q i ∧ ∀ j ∈ I, i ≠ j →
      act q (edge i j) = edge (letter q i) (letter q j) ∧
      act q (arr i j) = arr (letter q i) (letter q j) := by decide +kernel

theorem action_inj {q : Quad} (hq : q ∈ orders) : Function.Injective (act q) := by
  have he := (action_types q hq).1
  have hin : ∀ x ∈ V, act q x ∈ V := by
    intro x hx
    have hh := mem_image_of_mem (act q) hx
    rw [he] at hh
    exact hh
  have hout : ∀ x, x ∉ V → act q x = x := by
    intro x hx
    simp [act,hx]
  intro x y h
  by_cases hx : x ∈ V
  · by_cases hy : y ∈ V
    · have hi := card_image_iff.mp (congrArg Finset.card he)
      exact hi hx hy h
    · exact (hy ((h.trans (hout y hy)) ▸ hin x hx)).elim
  · by_cases hy : y ∈ V
    · exact (hx ((h.symm.trans (hout x hx)) ▸ hin y hy)).elim
    · exact (hout x hx).symm.trans (h.trans (hout y hy))

theorem action_orders : ∀ q ∈ orders, ∀ p ∈ orders, reorder q p ∈ orders := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem action_rule : ∀ q ∈ orders, ∀ p ∈ orders, ∀ r ∈ (range 9).erase 0,
    (rule r p).image (act q) = rule r (reorder q p) := by decide +kernel

theorem action_blocks {q : Quad} (hq : q ∈ orders) : rename (act q) blocks = blocks := by
  have hi : Function.Injective (fun t : Points => t.image (act q)) := by
    intro a b h
    exact Finset.Subset.antisymm ((image_subset_image_iff (action_inj hq)).mp (le_of_eq h))
      ((image_subset_image_iff (action_inj hq)).mp (le_of_eq h.symm))
  apply eq_of_subset_of_card_le _ (card_image_of_injective blocks hi).ge
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨r,hr,hu⟩ := mem_biUnion.mp hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  exact mem_biUnion.mpr ⟨r,hr,mem_image.mpr
    ⟨_,action_orders q hq p hp,(action_rule q hq p hp r hr).symm⟩⟩

theorem move_free {q : Quad} (hq : q ∈ orders) {S : Points} (hs : S ⊆ V)
    (hf : Free blocks S) : S.image (act q) ⊆ V ∧ Free blocks (S.image (act q)) ∧
    (S.image (act q)).card = S.card := by
  have hi := image_mono (act q) hs
  rw [(action_types q hq).1] at hi
  have hh := (free_rename (action_inj hq)).mpr hf
  rw [action_blocks hq] at hh
  exact ⟨hi,hh,card_image_of_injective _ (action_inj hq)⟩

end A401266Lean.FourLetters
