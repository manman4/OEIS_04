import A404152Lean.Placement

/-! The three layouts and their coverage. No inspection of the
computed output is required until the terminal tests. -/
namespace A404152Lean.Cone
open Finset

noncomputable def finalLayout (N : Policy) (n : ℕ) (o : Bool) (m : ℕ) : Layout :=
  (series N n o m).layout

variable {S : Finset ℤ} {n m : ℕ}

theorem parity_union (S : Finset ℤ) : evens S ∪ odds S = S :=
  filter_union_filter_not_eq _ _

theorem even_run (N : Policy) (c : Candidate S)
    (a : (evens S).card = n) (b : (odds S).card = m) :
    Located (finalLayout N n false m) S := by
  have p := c.pos.subset (show evens S ⊆ S from filter_subset _ _)
  have q := c.pos.subset (show odds S ⊆ S from filter_subset _ _)
  have h : Placed (series N n false (odds S).card) (evens S) (odds S) := by
    apply series_placed (o := false) N a p _ c.even_start.1 q
    · intro z i
      have := (mem_filter.mp i).2
      simp
      omega
    · rw [parity_union]
      exact c.all_sixes
    · intro z i
      have := (mem_filter.mp i).2
      simp only [Bool.false_eq_true,false_iff]
      omega
  rw [b] at h
  have l := h.located
  rw [parity_union] at l
  exact l

theorem odd_run (N : Policy) (c : Candidate S)
    (a : (odds S).card = n) (b : (evens S).card = m) :
    Located (finalLayout N n true m) S := by
  have p := c.pos.subset (show odds S ⊆ S from filter_subset _ _)
  have q := c.pos.subset (show evens S ⊆ S from filter_subset _ _)
  have cl : Clauses (odds S) 6 := by
    intro T i
    obtain ⟨s,d⟩ := mem_powersetCard.mp i
    exact c.all_sixes T (mem_powersetCard.mpr ⟨s.trans (filter_subset _ _),d⟩)
  have h : Placed (series N n true (evens S).card) (odds S) (evens S) := by
    apply series_placed (o := true) N a p _ cl q
    · intro z i
      have := (mem_filter.mp i).2
      simp
      omega
    · rw [union_comm,parity_union]
      exact c.all_sixes
    · intro z i
      have := (mem_filter.mp i).2
      simp
      omega
  rw [b] at h
  have l := h.located
  rw [union_comm,parity_union] at l
  exact l

theorem split_runs (N : Policy) :
    SplitCoverage (finalLayout N 8 false 7) (finalLayout N 8 true 7)
      (finalLayout N 9 false 6) := by
  constructor
  · intro A c e
    have := parity_count A
    have := c.size
    exact even_run N c e (by omega)
  · intro A c e
    have := parity_count A
    have := c.size
    exact odd_run N c (by omega) e
  · intro A c e
    have := parity_count A
    have := c.size
    exact even_run N c e (by omega)

structure SplitChecks (N : Policy) : Prop where
  even8 : TerminalTest (finalLayout N 8 false 7)
  odd8 : TerminalTest (finalLayout N 8 true 7)
  even9 : TerminalTest (finalLayout N 9 false 6)

theorem SplitChecks.coverage {N : Policy} (checks : SplitChecks N) : RayCoverage :=
  coverage_of_splits (split_runs N) checks.even8 checks.odd8 checks.even9

theorem interval_of_runs {N : Policy} (s : SingleChecks) (t : SplitChecks N)
    (u : UpperChecks) {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 43) : h n = value n :=
  interval_of_checks s t.coverage u lo hi

theorem terms_of_runs {N : Policy} (s : SingleChecks) (t : SplitChecks N)
    (u : UpperChecks) :
    [h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,h 10,h 11,
     h 12,h 13,h 14,h 15,h 16,h 17,h 18,h 19,h 20,h 21,h 22,
     h 23,h 24,h 25,h 26,h 27,h 28,h 29,h 30,h 31,h 32,h 33,
     h 34,h 35,h 36,h 37,h 38,h 39,h 40,h 41,h 42,h 43] =
    [1,1,2,2,2,3,3,3,3,3,3,
     4,4,4,4,4,4,4,4,5,5,5,
     5,5,5,5,5,5,5,6,6,6,6,
     6,6,6,6,6,6,6,6,6,6] := by
  obtain ⟨six,ten,nine⟩ := s.bounds
  exact terms_of_reductions six ten nine t.coverage u

end A404152Lean.Cone
