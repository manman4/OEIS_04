import A404152Lean.RowEncoding

/-! Integer bounds for the short rows and subset-sum arrays.
The bounds assume that the checked coordinate limits hold. -/
namespace A404152Lean.Cone
open Finset

variable {ι : Type} {a b S : Finset ι}

/-- An unused slot stands for the zero entry, distinct from all real indices. -/
noncomputable def pad (s : Finset ι) : List (Option ι) :=
  s.toList.map some ++ List.replicate (5 - s.card) none

theorem side_sizes [DecidableEq ι] (small : S.card ≤ 6)
    (ha : a ⊆ S) (hb : b ⊆ S \ a) (n : b.Nonempty) (lt : b.card < a.card) :
    a.card + b.card ≤ 6 ∧ a.card ≤ 5 ∧ b.card ≤ 5 := by
  have t := card_le_card hb
  rw [card_sdiff_of_subset ha] at t
  have := card_le_card ha
  have := card_pos.mpr n
  omega

theorem pad_length (h : a.card ≤ 5) : (pad a).length = 5 := by
  simp [pad]
  omega

theorem pad_count [DecidableEq ι] (a : Finset ι) :
    (pad a).count none = 5 - a.card := by
  have z : none ∉ a.toList.map (@some ι) := by simp
  rw [pad,List.count_append,List.count_eq_zero_of_not_mem z]
  simp

theorem terms_eq [DecidableEq ι] (ha : a.card ≤ 5) (hb : b.card ≤ 5) :
    10 - (pad a).count none - (pad b).count none = a.card + b.card := by
  rw [pad_count,pad_count]
  omega

def entry (v : ι → ℤ) (i : Option ι) : ℤ := i.elim 0 v

theorem pad_sum (a : Finset ι) (v : ι → ℤ) :
    ((pad a).map (entry v)).sum = ∑ i ∈ a, v i := by
  have e : entry v ∘ some = v := rfl
  rw [pad,List.map_append,List.map_map,e,List.sum_append,sum_map_toList]
  simp [entry]

def paired (v : ι → ℤ) (xs ys : List (Option ι)) : ℤ :=
  (List.zipWith (fun i j => entry v i - entry v j) xs ys).sum

theorem paired_eq (v : ι → ℤ) (xs ys : List (Option ι)) (e : xs.length = ys.length) :
    paired v xs ys = (xs.map (entry v)).sum - (ys.map (entry v)).sum := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [paired]
  | cons x xs ih =>
    cases ys with
    | nil => simp at e
    | cons y ys =>
      have h := ih ys (by simpa using e)
      change (entry v x - entry v y) + paired v xs ys = _
      rw [h,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      omega

theorem eval_eq (v : ι → ℤ) (ha : a.card ≤ 5) (hb : b.card ≤ 5) :
    paired v (pad a) (pad b) = (∑ i ∈ a, v i) - ∑ i ∈ b, v i := by
  rw [paired_eq v _ _ ((pad_length ha).trans (pad_length hb).symm),pad_sum,pad_sum]

theorem short_sum (a : Finset ι) (v : ι → ℤ) (M : ℤ)
    (h : ∀ i ∈ a, |v i| ≤ M) : |∑ i ∈ a, v i| ≤ a.card * M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [nsmul_eq_mul] using a.sum_le_card_nsmul (fun i => |v i|) M h

theorem eval_bound (v : ι → ℤ) (h : ∀ i, |v i| ≤ 100000000)
    (k : a.card + b.card ≤ 6) :
    |(∑ i ∈ a, v i) - ∑ i ∈ b, v i| ≤ 600000000 := by
  apply (abs_sub _ _).trans
  have := short_sum a v 100000000 (fun i _ => h i)
  have := short_sum b v 100000000 (fun i _ => h i)
  omega

theorem raw_bound {d e x y : ℤ} (hd : |d| ≤ 600000000) (he : |e| ≤ 600000000)
    (hx : |x| ≤ 100000000) (hy : |y| ≤ 100000000) :
    |d*y - e*x| ≤ 120000000000000000 := by
  apply (abs_sub _ _).trans
  have prod (a b : ℤ) : |a*b| = |a| * |b| := by
    simp only [Int.abs_eq_natAbs,Int.natAbs_mul,Nat.cast_mul]
  rw [prod,prod]
  have u := mul_le_mul hd hy (abs_nonneg _) (by decide)
  have v := mul_le_mul he hx (abs_nonneg _) (by decide)
  exact add_le_add u v

theorem direct_index (v : ι → ℤ) (h : ∀ i ∈ a, |v i| ≤ 128) (k : a.card ≤ 7) :
    |∑ i ∈ a, v i| ≤ 896 ∧ 0 ≤ 896 + ∑ i ∈ a, v i ∧ 896 + ∑ i ∈ a, v i ≤ 1792 := by
  have t := abs_le.mp (short_sum a v 128 h)
  rw [abs_le]
  omega

theorem subset_index {i j : ℕ} (hi : i < 7) (hj : j < 2^i) : 2^i + j < 128 := by
  have h : 2^(i+1) ≤ (2:ℕ)^7 := Nat.pow_le_pow_right (by decide) hi
  rw [pow_succ] at h
  omega

theorem five_sum (v : ι → ℤ) (h : ∀ i ∈ a, |v i| ≤ 128) (k : a.card = 5) :
    |∑ i ∈ a, v i| ≤ 640 := by
  have t := short_sum a v 128 h
  omega


variable {κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- Choose the left side, then an arbitrary subset of the remaining
indices. Filtering removes at least the pair with both sides empty. -/
theorem row_count (f : κ → Row ι) (mask S : Finset κ) :
    (rows f mask S).length < 3 ^ S.card := by
  classical
  let choices := fun a : Finset κ =>
    (S \ a).powerset.filter fun b => b.Nonempty ∧ b.card < a.card ∧
      ((a ∩ mask).card + (b ∩ mask).card) % 2 = 0 ∧ Negative (equation f a b)
  have e : (rows f mask S).length = ∑ a ∈ S.powerset, (choices a).card := by
    simp only [rows,List.length_flatMap,List.length_map,length_toList,choices,sum_map_toList]
  have t : (3 : ℕ) ^ S.card = ∑ a ∈ S.powerset, 2 ^ (S \ a).card := by
    simpa using prod_add (fun _ : κ => (1 : ℕ)) (fun _ => 2) S
  rw [e,t]
  apply sum_lt_sum
  · intro a _
    rw [← card_powerset]
    exact card_le_card (filter_subset _ _)
  · refine ⟨∅,mem_powerset.mpr (empty_subset _),?_⟩
    have z : choices ∅ = ∅ := by
      ext b
      simp [choices]
    rw [z,card_empty]
    exact pow_pos (by decide) _

theorem below_sentinel (f : κ → Row ι) (mask S : Finset κ) (k : S.card ≤ 6) :
    (rows f mask S).length < 729 :=
  (row_count f mask S).trans_le (Nat.pow_le_pow_right (by decide) k)

end A404152Lean.Cone

