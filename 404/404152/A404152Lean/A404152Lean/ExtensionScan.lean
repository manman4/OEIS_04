import A404152Lean.Combinations
import A404152Lean.Reach
import Mathlib.Data.Finset.Sort

/-! The updating callback never stops early. During extension, the suffix
contains only fresh values, so no second membership test is needed. -/
namespace A404152Lean
open Finset

def visitUntil {α σ : Type} (step : σ → α → Bool × σ) : List α → σ → Bool × σ
  | [], q => (false,q)
  | x :: xs, q =>
    let r := step q x
    if r.1 then r else visitUntil step xs r.2

theorem visit_all {α σ : Type} (f : σ → α → σ) (xs : List α) (q : σ) :
    visitUntil (fun s x => (false,f s x)) xs q = (false,xs.foldl f q) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => exact ih (f q x)

noncomputable def updateMin (q : ℤ) (U : Finset ℤ) : ℤ := by
  classical
  exact if Good U then min q (U.sum id) else q

theorem scan_min_le (xs : List (Finset ℤ)) (q z : ℤ) :
    z ≤ xs.foldl updateMin q ↔ z ≤ q ∧ ∀ U ∈ xs, Good U → z ≤ U.sum id := by
  classical
  induction xs generalizing q with
  | nil => simp
  | cons U xs ih =>
    rw [List.foldl_cons,ih]
    by_cases h : Good U <;> simp [updateMin,h,and_assoc]

theorem visit_limit (xs : List ℤ) (d : xs.Nodup) :
    visitUntil (fun q U => (false,updateMin q U)) (chooseSets xs 5) 129 =
      (false,limit xs.toFinset) := by
  classical
  rw [visit_all]
  congr 1
  apply le_antisymm
  · apply le_min'
    intro z hz
    have b := (scan_min_le (chooseSets xs 5) 129 _).mp le_rfl
    rcases mem_insert.mp hz with rfl | i
    · exact b.1
    obtain ⟨U,u,rfl⟩ := mem_image.mp i
    obtain ⟨v,g⟩ := mem_filter.mp u
    exact b.2 U ((mem_choose d).mpr (mem_powersetCard.mp v)) g
  · apply (scan_min_le _ _ _).mpr
    refine ⟨min'_le _ _ (mem_insert_self _ _),?_⟩
    intro U u g
    exact min'_le _ _ (mem_insert_of_mem (mem_image.mpr
      ⟨U,mem_filter.mpr ⟨mem_powersetCard.mpr ((mem_choose d).mp u),g⟩,rfl⟩))

/-- The recursion without a separate freshness guard. -/
def search29 (A : Finset ℤ) : List ℤ → Prop
  | [] => 29 ≤ A.card
  | x :: xs => 29 ≤ A.card ∨ (29 ≤ A.card + (x :: xs).length ∧
      ((Allowed A x ∧ search29 (insert x A) xs) ∨ search29 A xs))

structure Prefix (P chosen : Finset ℤ) (xs : List ℤ) : Prop where
  distinct : xs.Nodup
  fresh : ∀ y ∈ xs, y ∉ P ∪ chosen
  bad : ¬ Has (P ∪ chosen) 6

variable {P C : Finset ℤ} {xs : List ℤ} {x : ℤ}

theorem Prefix.skip (p : Prefix P C (x::xs)) : Prefix P C xs :=
  ⟨(List.nodup_cons.mp p.distinct).2,fun y i => p.fresh y (List.mem_cons_of_mem _ i),p.bad⟩

theorem Prefix.take (p : Prefix P C (x::xs)) (ok : Allowed (P ∪ C) x) :
    Prefix P (insert x C) xs := by
  obtain ⟨n,d⟩ := List.nodup_cons.mp p.distinct
  refine ⟨d,?_,?_⟩
  · intro y i
    rw [union_insert]
    exact fun h => (mem_insert.mp h).elim (fun e => n (e ▸ i)) (p.skip.fresh y i)
  · rw [union_insert]
    exact (allowed_iff p.bad (p.fresh x (by simp))).mp ok

theorem search29_iff (p : Prefix P C xs) :
    search29 (P ∪ C) xs ↔ Reaches (P ∪ C) xs := by
  induction xs generalizing C with
  | nil => rfl
  | cons x xs ih =>
    rw [search29,Reaches,ih p.skip]
    have fresh := p.fresh x (by simp)
    by_cases ok : Allowed (P ∪ C) x
    · have t := ih (p.take ok)
      rw [union_insert] at t
      simp only [t,fresh,ok,not_false_eq_true,true_and]
    · simp [ok]

theorem choices_prefix (bad : ¬ Has P 6) : Prefix P ∅ (choices P).toList := by
  classical
  refine ⟨nodup_toList _,?_,by simpa⟩
  intro y i
  rw [union_empty]
  exact (mem_filter.mp (mem_toList.mp i)).2.2.1

/-- A finite test on the sorted positive list. -/
structure ScanReject (xs : List ℤ) : Prop where
  distinct : xs.Nodup
  size : xs.length = 15
  pos : Positive xs.toFinset
  bounded : ∀ x ∈ xs.toFinset, x ≤ 128
  noSix : ¬ ∃ U ∈ chooseSets xs 6, Scan (fun _ => 0) (nonemptySubsets U.toList)
  small : (visitUntil (fun q U => (false,updateMin q U)) (chooseSets xs 5) 129).2 ≤ 128
  exhausted : ¬ search29 xs.toFinset ((choices xs.toFinset).sort (· ≤ ·))

theorem ScanReject.rejected (s : ScanReject xs) : Rejected xs.toFinset := by
  have bad := mt (direct_has (k := 6) s.distinct).mp s.noSix
  refine ⟨(List.toFinset_card_of_nodup s.distinct).trans s.size,s.pos,s.bounded,bad,
    by simpa only [visit_limit xs s.distinct] using s.small,?_⟩
  let ys := (choices xs.toFinset).sort (· ≤ ·)
  have p : Prefix xs.toFinset ∅ ys := by
    refine ⟨Finset.sort_nodup _ _,?_,by simpa⟩
    intro y i
    exact (choices_prefix bad).fresh y (mem_toList.mpr ((Finset.mem_sort _).mp i))
  have e := search29_iff p
  rw [union_empty] at e
  intro h
  apply s.exhausted
  apply e.mpr
  rw [reaches_iff bad] at h ⊢
  simpa [CanExtend,ys] using h

end A404152Lean
