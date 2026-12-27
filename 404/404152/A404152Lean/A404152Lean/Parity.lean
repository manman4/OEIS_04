import A404152Lean.Normalize
import A404152Lean.Insertion

/-! The three parity splits of a positive 15-set in a normalized counterexample.
The positive-set bounds are intermediate goals for the cone search. -/

namespace A404152Lean
open Finset

def PositiveBound (m k : ℕ) : Prop :=
  ∀ A : Finset ℤ, A.card = m → Positive A → Has A k

def OddBound : Prop :=
  ∀ A : Finset ℤ, A.card = 9 → Positive A → (∀ x ∈ A, x % 2 = 1) → Has A 6

theorem lower_twelve (p : PositiveBound 6 4) : 4 ≤ h 12 :=
  positive_reduction (m := 6) (by decide) p

theorem lower_twenty (p : PositiveBound 10 5) : 5 ≤ h 20 :=
  positive_reduction (m := 10) (by decide) p

def evens (S : Finset ℤ) := S.filter (fun x => 2 ∣ x)
def odds (S : Finset ℤ) := S.filter (fun x => ¬ 2 ∣ x)

theorem parity_count (S : Finset ℤ) : (evens S).card + (odds S).card = S.card :=
  card_filter_add_card_filter_not _

variable {A S : Finset ℤ}

theorem Normalized.no_even_five (r : Normalized A) (s : S ⊆ A) (p : Positive S) :
    ¬ Has (evens S) 5 := by
  rintro ⟨U,u,c,g⟩
  obtain ⟨x,hx,odd⟩ := r.prim.has_odd
  have even : ∀ y ∈ U, 2 ∣ y := fun _ i => (mem_filter.mp (u i)).2
  have sub : U ⊆ S := u.trans (filter_subset _ _)
  have ne : x ∉ U := fun i => by have := even x i; omega
  exact r.bad ⟨insert x U,insert_subset_iff.mpr ⟨hx,sub.trans s⟩,
    by rw [card_insert_of_notMem ne,c],g.add_odd (p.subset sub) even odd⟩

theorem even_limit (g : PositiveBound 10 5) (p : Positive S)
    (bad : ¬ Has (evens S) 5) : (evens S).card ≤ 9 := by
  by_contra no
  obtain ⟨U,u,c⟩ := exists_subset_card_eq (show 10 ≤ (evens S).card by omega)
  exact bad ((g U c (p.subset (u.trans (filter_subset _ _)))).mono u)

theorem odd_limit (g : OddBound) (p : Positive S)
    (bad : ¬ Has S 6) : (odds S).card ≤ 8 := by
  by_contra no
  obtain ⟨U,u,c⟩ := exists_subset_card_eq (show 9 ≤ (odds S).card by omega)
  have sub : U ⊆ S := u.trans (filter_subset _ _)
  have parity : ∀ x ∈ U, x % 2 = 1 := by
    intro x i
    have : ¬ 2 ∣ x := (mem_filter.mp (u i)).2
    omega
  exact bad ((g U c (p.subset sub) parity).mono sub)

def Split (S : Finset ℤ) : Prop :=
  ((evens S).card = 8 ∧ (odds S).card = 7) ∨
  ((evens S).card = 7 ∧ (odds S).card = 8) ∨
  ((evens S).card = 9 ∧ (odds S).card = 6)

structure Candidate (S : Finset ℤ) : Prop where
  size : S.card = 15
  pos : Positive S
  noSix : ¬ Has S 6
  noFive : ¬ Has (evens S) 5
  split : Split S

theorem Normalized.candidate (r : Normalized A) (ten : PositiveBound 10 5)
    (nine : OddBound) : ∃ S ⊆ A, Candidate S := by
  obtain ⟨U,u,c⟩ := exists_subset_card_eq r.many
  have sub : U ⊆ A := u.trans (filter_subset _ _)
  have pos : Positive U := fun _ i => (mem_filter.mp (u i)).2
  have no6 : ¬ Has U 6 := fun g => r.bad (g.mono sub)
  have no5 := r.no_even_five sub pos
  have e := even_limit ten pos no5
  have o := odd_limit nine pos no6
  have sum := parity_count U
  exact ⟨U,sub,c,pos,no6,no5,by unfold Split; omega⟩

theorem omit_five_even (no5 : ¬ Has (evens S) 5) {B : Finset ℤ}
    (s : B ⊆ S) (b : B.card = 6) (o : (odds B).card ≤ 1) : ¬ Good B := by
  have q : evens B ⊆ evens S := filter_subset_filter _ s
  have eq := parity_count B
  obtain ⟨U,u,c⟩ := exists_subset_card_eq (show 5 ≤ (evens B).card by omega)
  exact fun g => no5 ⟨U,u.trans q,c,g.subset (u.trans (filter_subset _ _))⟩

theorem lower_thirty (ten : PositiveBound 10 5) (nine : OddBound)
    (exclude : ∀ A, Normalized A → ∀ S ⊆ A, Candidate S → False) : 6 ≤ h 30 := by
  apply le_h.mpr
  intro B b
  by_contra bad
  obtain ⟨C,r⟩ := normalize30 b bad
  obtain ⟨U,u,c⟩ := r.candidate ten nine
  exact exclude C r U u c

end A404152Lean
