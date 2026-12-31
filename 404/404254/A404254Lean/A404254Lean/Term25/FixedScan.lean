import A404254Lean.Term25.Submask
import A404254Lean.Term25.Rows

namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

open Mask
variable {G : Graph} {s C Q A U X Y : Vertices} {v x n : ℕ}

/-- A must/may loop with arbitrary local numbering of the columns. -/
def Tested (U X Y : Vertices) :=
  U ⊆ X ∧ X ⊆ Y ∧ ∀ (f : ℕ → ℕ) (n m : ℕ), Y.image f = bits n m →
    ∃! b, b ∈ down m m ∧ b < 2^n ∧ U.image f ⊆ bits n b ∧ bits n b = X.image f

theorem test_loop (p : U ⊆ X) (q : X ⊆ Y) : Tested U X Y := by
  refine ⟨p,q,?_⟩
  intro f n m e
  obtain ⟨b,⟨l,d,t⟩,only⟩ := submasks (show X.image f ⊆ bits n m by
    rw [← e]; exact image_subset_image q)
  refine ⟨b,⟨(all_submasks ..).mpr d,l,by rw [t]; exact image_subset_image p,t⟩,?_⟩
  exact fun a h => only a ⟨h.2.1,(all_submasks ..).mp h.1,h.2.2.2⟩

def FixedScan (G : Graph) (M A : Vertices) (x : ℕ) :=
  Tested (A.filter fun y => ¬ApartOK G M x y) (G.nbr A x)
    (A.filter fun y => PairOK G M x y)

theorem scan_fixed (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (p : A ⊆ G.nbr s v) (h : x ∈ G.nbr s v \ A) : FixedScan G (G.miss s v) A x := by
  obtain ⟨l,o⟩ := mem_sdiff.mp h
  have flags (y) (j : y ∈ A) := pair_flags b a m l (p j) (fun e => o (e ▸ j))
  apply test_loop
  · intro y u
    obtain ⟨j,r⟩ := mem_filter.mp u
    exact mem_filter.mpr ⟨j,Classical.byContradiction fun d => r ((flags y j).2.1 d)⟩
  intro y u
  obtain ⟨j,r⟩ := mem_filter.mp u
  exact mem_filter.mpr ⟨j,(flags y j).1 r⟩

end A404254Lean.Term25
