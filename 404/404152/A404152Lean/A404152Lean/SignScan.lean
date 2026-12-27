import A404152Lean.Selection

/-! A pair of booleans represents the positive and negative flag bits.
Once both are set the remaining generators cannot change the result. -/
namespace A404152Lean.Cone
variable {ι : Type}

def flags (L : Row ι) : List (Point ι) → Bool → Bool → Bool × Bool
  | [], p, n => (p,n)
  | x :: xs, p, n =>
    if p && n then (true,true)
    else flags L xs (p || decide (0 < L x)) (n || decide (L x < 0))

theorem flags_spec (L : Row ι) (xs : List (Point ι)) (p n : Bool) :
    ((flags L xs p n).1 = true ↔ p = true ∨ ∃ x ∈ xs, 0 < L x) ∧
    ((flags L xs p n).2 = true ↔ n = true ∨ ∃ x ∈ xs, L x < 0) := by
  induction xs generalizing p n with
  | nil => simp [flags]
  | cons x xs ih =>
    rw [flags]
    split
    · rename_i h
      obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
      simp [a,b]
    · rw [(ih _ _).1,(ih _ _).2]
      simp [or_assoc]

def signScan (L : Row ι) (xs : List (Point ι)) := flags L xs false false

theorem scan_mixed (L : Row ι) (xs : List (Point ι)) :
    signScan L xs = (true,true) ↔ Mixed {x | x ∈ xs} L := by
  obtain ⟨u,v⟩ := flags_spec L xs false false
  simp only [Bool.false_eq_true,false_or] at u v
  constructor
  · intro e
    unfold signScan at e
    exact ⟨u.mp (by rw [e]),v.mp (by rw [e])⟩
  · intro m
    exact Prod.ext (u.mpr m.1) (v.mpr m.2)

theorem scan_zero (L : Row ι) (xs : List (Point ι)) :
    signScan L xs = (false,false) ↔ Vanishes {x | x ∈ xs} L := by
  obtain ⟨u,v⟩ := flags_spec L xs false false
  simp only [Bool.false_eq_true,false_or] at u v
  constructor
  · intro e x i
    unfold signScan at e
    exact le_antisymm (le_of_not_gt fun h => by
      have := u.mpr ⟨x,i,h⟩
      simp [e] at this) (le_of_not_gt fun h => by
      have := v.mpr ⟨x,i,h⟩
      simp [e] at this)
  · intro z
    apply Prod.ext
    · apply Bool.eq_false_iff.mpr
      intro e
      obtain ⟨x,i,p⟩ := u.mp e
      exact p.ne (z x i).symm
    · apply Bool.eq_false_iff.mpr
      intro e
      obtain ⟨x,i,p⟩ := v.mp e
      exact p.ne (z x i)

theorem scan_options (L : Row ι) (xs : List (Point ι)) (c : Group ι) :
    L ∈ options {x | x ∈ xs} c ↔ L ∈ c ∧ signScan L xs = (true,true) := by
  rw [mem_options,scan_mixed]

theorem scan_one_sign [Fintype ι] (L : Row ι) (xs : List (Point ι))
    (r : Regular {x | x ∈ xs}) (v : Live {x | x ∈ xs})
    {x : Point ι} (h : Hull {y | y ∈ xs} x) (p : Interior x)
    (a : signScan L xs ≠ (false,false)) (b : signScan L xs ≠ (true,true)) : L x ≠ 0 :=
  fun e => b ((scan_mixed L xs).mpr
    (necessary_signs r v h p e (fun z => a ((scan_zero L xs).mpr z))))

end A404152Lean.Cone
