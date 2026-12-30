import A404254Lean.OutsideThin
import A404254Lean.Ramsey

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
variable {f : ℕ → ℕ}

variable {H : Graph} {V A B : Vertices}

theorem Patch.impossible21 (h : Patch G H V s) (n : V.card = 21) : False := by
  have size := card_sdiff_of_subset h.sub
  rw [n,h.red.size] at size
  obtain ⟨A,m,l⟩ := exists_subset_card_eq (show 7 ≤ (V \ s).card by omega)
  exact h.outsideThin (tri_mono m (h.hit A (Subset.trans m sdiff_subset) l))

theorem noInnerTwelve (n : V.card = 21) (g : G.free V 5) (h : G.hits V 7)
    (m : s ⊆ V) (d : s.card = 12) (off : G.free s 4) : False := by
  have a' := alpha_three g h (by omega)
  have r : G.Twelve s := ⟨d,off,alpha_sub m a',hits_sub m h⟩
  exact (r.patch m h g).impossible21 n

theorem degreeEleven (n : V.card = 21) (g : G.free V 5) (h : G.hits V 7) :
    ∀ x ∈ V, (G.nbr V x).card ≤ 11 := by
  intro x m
  by_contra! large
  obtain ⟨s,t',sz⟩ := exists_subset_card_eq (show 12 ≤ (G.nbr V x).card by omega)
  exact noInnerTwelve n g h (Subset.trans t' (nbr_subset ..)) sz (free_sub t' (nbr_free m g))

end A404254Lean.Graph
