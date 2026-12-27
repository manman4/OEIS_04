import A404152Lean.SplitRuns

/-! Propagate the endpoint bounds through the two arrays used for output. -/
namespace A404152Lean.Envelope

structure Cell where
  lo : ℕ
  hi : ℕ

def Holds (i : ℕ) (c : Cell) : Prop := c.lo ≤ h i ∧ h i ≤ c.hi

def start : Cell := ⟨0,44⟩

def raiseAt (i l k : ℕ) (c : Cell) : Cell :=
  if l ≤ i then ⟨max c.lo k,c.hi⟩ else c

def lowerAt (i r k : ℕ) (c : Cell) : Cell :=
  if i ≤ r then ⟨c.lo,min c.hi k⟩ else c

variable {i l r k : ℕ} {c : Cell}

theorem start_holds (b : i ≤ 43) : Holds i start :=
  ⟨Nat.zero_le _,(h_le i).trans (by change i ≤ 44; omega)⟩

theorem raise_holds (p : k ≤ h l) (old : Holds i c) : Holds i (raiseAt i l k c) := by
  unfold raiseAt
  split
  · exact ⟨max_le old.1 (p.trans (h_mono ‹l ≤ i›)),old.2⟩
  · exact old

theorem lower_holds (p : h r ≤ k) (old : Holds i c) : Holds i (lowerAt i r k c) := by
  unfold lowerAt
  split
  · exact ⟨old.1,le_min old.2 ((h_mono ‹i ≤ r›).trans p)⟩
  · exact old

theorem exact_of_equal (p : Holds i c) (e : c.lo = c.hi) : h i = c.lo :=
  le_antisymm (p.2.trans e.ge) p.1

def finish (i : ℕ) : Cell :=
  start |> raiseAt i 1 1 |> raiseAt i 3 2 |> raiseAt i 6 3
    |> raiseAt i 12 4 |> raiseAt i 20 5 |> raiseAt i 30 6
    |> lowerAt i 2 1 |> lowerAt i 5 2 |> lowerAt i 11 3
    |> lowerAt i 19 4 |> lowerAt i 29 5 |> lowerAt i 43 6

theorem finish_holds {N : Cone.Policy} (s : Cone.SingleChecks) (t : Cone.SplitChecks N)
    (u : UpperChecks) (b : i ≤ 43) : Holds i (finish i) := by
  obtain ⟨six,ten,nine⟩ := s.bounds
  obtain ⟨p,q,r⟩ := remaining_upper u
  exact start_holds b |> raise_holds h_one |> raise_holds h_three |> raise_holds h_six
    |> raise_holds (lower_twelve six) |> raise_holds (lower_twenty ten)
    |> raise_holds (lower_thirty_of_rays ten nine t.coverage)
    |> lower_holds h_two |> lower_holds h_five |> lower_holds h_eleven
    |> lower_holds p |> lower_holds q |> lower_holds r

theorem finish_equal (a : 1 ≤ i) (b : i ≤ 43) :
    (finish i).lo = (finish i).hi ∧ (finish i).lo = value i := by
  have all : ∀ j : Fin 43, (finish (j.val+1)).lo = (finish (j.val+1)).hi ∧
      (finish (j.val+1)).lo = value (j.val+1) := by decide
  simpa only [Nat.sub_add_cancel a] using all ⟨i-1,by omega⟩

theorem output_correct {N : Cone.Policy} (s : Cone.SingleChecks) (t : Cone.SplitChecks N)
    (u : UpperChecks) (a : 1 ≤ i) (b : i ≤ 43) : h i = value i := by
  obtain ⟨e,v⟩ := finish_equal a b
  exact (exact_of_equal (finish_holds s t u b) e).trans v

end A404152Lean.Envelope
