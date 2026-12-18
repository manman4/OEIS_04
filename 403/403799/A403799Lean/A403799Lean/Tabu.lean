import A403799Lean.UpperBounds

/-! The tabu search changes one edge at a time. Its cached counts and signed
penalty updates agree with recomputation for any sequence of such moves.
The upper bound still uses the independent four-set verifier. -/
namespace A403799
open Finset
variable {n k : ℕ}

def recolor (c : Coloring n k) (e : Finset (Fin n)) (b : Fin k) : Coloring n k :=
  fun x => if x = e then b else c x

def occurrences (c : Coloring n k) (s : Finset (Fin n)) (a : Fin k) :=
  ((edges s).filter (fun x => c x = a)).card

def distinctColors (c : Coloring n k) (s : Finset (Fin n)) := ((edges s).image c).card

/-- Delete the edited edge before counting. This also accounts for colours
other than the old and new ones, whose multiplicities stay fixed. -/
lemma split_occurrences (c : Coloring n k) {s e : Finset (Fin n)} (he : e ∈ edges s)
    (a : Fin k) :
    occurrences c s a =
      (((edges s).erase e).filter (fun x => c x = a)).card + if c e = a then 1 else 0 := by
  unfold occurrences
  conv => lhs; rw [← insert_erase he]
  by_cases h : c e = a <;> simp [filter_insert,h]

theorem update_occurrences (c : Coloring n k) {s e : Finset (Fin n)} (he : e ∈ edges s)
    (b a : Fin k) :
    occurrences (recolor c e b) s a + (if c e = a then 1 else 0) =
      occurrences c s a + (if b = a then 1 else 0) := by
  rw [split_occurrences _ he, split_occurrences c he]
  have eq : ((edges s).erase e).filter (fun x => recolor c e b x = a) =
      ((edges s).erase e).filter (fun x => c x = a) :=
    filter_congr (fun x hx => by simp [recolor,(mem_erase.mp hx).1])
  rw [eq]
  simp only [recolor, if_true]
  omega

def nextDistinct (c : Coloring n k) (s e : Finset (Fin n)) (b : Fin k) :=
  distinctColors c s - (if occurrences c s (c e) = 1 then 1 else 0) +
    (if occurrences c s b = 0 then 1 else 0)

/-- The old colour disappears exactly at multiplicity one. The new one
appears exactly at multiplicity zero. -/
theorem update_distinct (c : Coloring n k) {s e : Finset (Fin n)} (he : e ∈ edges s)
    {b : Fin k} (ne : b ≠ c e) :
    distinctColors (recolor c e b) s = nextDistinct c s e b := by
  let U := (edges s).erase e
  have seen (a : Fin k) : a ∈ U.image c ↔ 0 < (U.filter (fun x => c x = a)).card := by
    simp [card_pos, Finset.Nonempty]
  have dropOld : occurrences c s (c e) = 1 ↔ c e ∉ U.image c := by
    rw [split_occurrences _ he,seen]
    simp [U]
  have addNew : occurrences c s b = 0 ↔ b ∉ U.image c := by
    rw [split_occurrences _ he,seen]
    simp [U,ne.symm]
  have before : (edges s).image c = insert (c e) (U.image c) := by
    rw [← image_insert,show insert e U = edges s from insert_erase he]
  have after : (edges s).image (recolor c e b) = insert b (U.image c) := by
    have eq : U.image (recolor c e b) = U.image c :=
      image_congr (fun x hx => by simp [recolor,(mem_erase.mp hx).1])
    conv => lhs; rw [← insert_erase he,image_insert]
    rw [show (edges s).erase e = U from rfl,eq]
    simp [recolor]
  unfold nextDistinct distinctColors
  simp only [dropOld,addNew,before,after]
  by_cases a : c e ∈ U.image c <;> by_cases d : b ∈ U.image c <;>
    simp [a,d,card_insert_of_notMem]

def penalty (d : ℕ) : ℤ := ↑(5 - d : ℕ)

def energy (c : Coloring n k) : ℤ :=
  ∑ s ∈ (univ : Finset (Fin n)).powersetCard 4, penalty (distinctColors c s)

def moveDelta (c : Coloring n k) (e : Finset (Fin n)) (b : Fin k) : ℤ :=
  ∑ s ∈ ((univ : Finset (Fin n)).powersetCard 4).filter (fun s => e ∈ edges s),
    (penalty (nextDistinct c s e b) - penalty (distinctColors c s))

theorem untouched (c : Coloring n k) {s e : Finset (Fin n)} (h : e ∉ edges s)
    (b : Fin k) : distinctColors (recolor c e b) s = distinctColors c s ∧
      ∀ a, occurrences (recolor c e b) s a = occurrences c s a := by
  have same (x) (hx : x ∈ edges s) : recolor c e b x = c x := by
    have ne : x ≠ e := fun eq => h (eq ▸ hx)
    simp [recolor,ne]
  exact ⟨congrArg card (image_congr same),
    fun a => congrArg card (filter_congr (fun x hx => by rw [same x hx]))⟩

theorem update_energy (c : Coloring n k) (e : Finset (Fin n)) {b : Fin k} (ne : b ≠ c e) :
    energy (recolor c e b) = energy c + moveDelta c e b := by
  rw [add_comm,← sub_eq_iff_eq_add]
  unfold energy moveDelta
  rw [← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases h : e ∈ edges s
  · rw [if_pos h,update_distinct c h ne]
  · rw [if_neg h,(untouched c h b).1,sub_self]

theorem energy_zero_iff (c : Coloring n k) : energy c = 0 ↔ Valid c := by
  unfold energy
  rw [sum_eq_zero_iff_of_nonneg (f := fun s => penalty (distinctColors c s))
    (fun _ _ => Int.natCast_nonneg _)]
  simp [penalty, Nat.sub_eq_zero_iff_le,mem_powersetCard,distinctColors,Valid]

theorem zero_after_move (c : Coloring n k) (e : Finset (Fin n)) {b : Fin k} (ne : b ≠ c e) :
    energy c + moveDelta c e b = 0 ↔ passes (recolor c e b) = true := by
  rw [← update_energy c e ne,energy_zero_iff,passes_iff]

end A403799
