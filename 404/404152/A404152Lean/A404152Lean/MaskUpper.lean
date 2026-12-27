import A404152Lean.Insertion
import Mathlib.Data.Finset.Sort
import A404152Lean.MaskSums
import A404152Lean.Upper

/-! The odd-support test and the even sign masks used for an upper witness. -/
namespace A404152Lean.Mask
open Finset

variable {T L S : Finset ℤ} {k m b : ℕ} {v : ℕ → ℤ}

theorem signed_zero (s : L ⊆ T) :
    T.sum (signAt L) = 0 ↔ L.sum id = (T \ L).sum id := by
  have a : L.sum (signAt L) = -L.sum id := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun i hi => by simp [signAt,hi])
  have c : (T \ L).sum (signAt L) = (T \ L).sum id :=
    sum_congr rfl (fun i hi => by simp [signAt,(mem_sdiff.mp hi).2])
  rw [← sum_sdiff s,a,c]
  omega

theorem sides_nonempty (p : Positive T) (n : T.Nonempty)
    (s : L ⊆ T) (e : L.sum id = (T \ L).sum id) : L.Nonempty ∧ L ≠ T := by
  have q : 0 < T.sum id := p.sum_pos n
  constructor
  · by_contra! z
    exact q.ne (by simpa [z] using e)
  · rintro rfl
    exact q.ne' (by simpa using e)

theorem total_image (j : Set.InjOn v (bits m)) :
    total v m = ((bits m).image v).sum id := by
  rw [sum_image j]; rfl

theorem partition_eq (j : Set.InjOn v (bits m)) (s : bits b ⊆ bits m) :
    total v b = total v (m ^^^ b) ↔
      ((bits m).image v).sum (signAt ((bits b).image v)) = 0 := by
  have x : bits (m ^^^ b) ⊆ bits m := by rw [bits_xor s]; exact sdiff_subset
  rw [signed_zero (image_subset_image s),total_image (j.mono (coe_subset.mpr s)),
    total_image (j.mono (coe_subset.mpr x)),bits_xor s,image_sdiff_of_injOn j s]

theorem proper_masks : m < 2^k - 1 ↔ bits m ⊂ range k := by
  constructor
  · intro h
    have s : bits m ⊆ range k := bits_range.mpr (by omega)
    refine ⟨s,fun t => h.not_ge (sub_le ?_)⟩
    rwa [bits_full]
  · rintro ⟨s,t⟩
    rw [← bits_full] at s t
    exact (sub_le s).lt_of_ne (fun e => t (by rw [e]))

def CutTest (v : ℕ → ℤ) (k : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m < 2^k-1 ∧ (bits m).card % 2 = 1 ∧
    ∃ b ∈ descend m (prev m m), total v b = total v (m ^^^ b)

theorem cut_iff (j : Set.InjOn v (range k)) (p : Positive ((range k).image v)) :
    CutTest v k ↔ OddCut ((range k).image v) := by
  constructor
  · rintro ⟨m,_,h,o,b,i,e⟩
    have s := proper_masks.mp h
    have t := (proper_submasks.mp i).2.1
    have u := j.mono (coe_subset.mpr s.1)
    refine ⟨_,mem_powerset.mpr (image_subset_image s.1),?_,?_,_,
      mem_powerset.mpr (image_subset_image t),(partition_eq u t).mp e⟩
    · intro eq
      have lt := card_lt_card s
      have c := congrArg Finset.card eq
      rw [card_image_of_injOn u,card_image_of_injOn j] at c
      exact lt.ne c
    · rwa [card_image_of_injOn u]
  · rintro ⟨T,i,ne,o,L,l,z⟩
    have s := mem_powerset.mp i
    have t := mem_powerset.mp l
    obtain ⟨a,ha,rfl⟩ := subset_image_iff.mp s
    obtain ⟨m,rfl⟩ := exists_mask a
    have u := j.mono (coe_subset.mpr ha)
    rw [card_image_of_injOn u] at o
    have q : (bits m).Nonempty := card_pos.mp (by omega)
    have nz := sides_nonempty (p.subset s) (image_nonempty.mpr q) t ((signed_zero t).mp z)
    obtain ⟨a,ab,rfl⟩ := subset_image_iff.mp t
    obtain ⟨b,rfl⟩ := exists_mask a
    refine ⟨m,positive.mpr q,proper_masks.mpr ⟨ha,fun h =>
      ne (congrArg (image v) (Subset.antisymm ha h))⟩,o,b,?_,(partition_eq u ab).mpr z⟩
    exact proper_submasks.mpr ⟨positive.mpr (image_nonempty.mp nz.1),ab,
      fun h => nz.2 (congrArg (image v) (Subset.antisymm ab h))⟩

theorem signs_iff (j : Set.InjOn v (range k)) (h : 0 < k) :
    (∀ m : ℕ, m < 2^k → m % 2 = 0 →
      ¬ Good (signed ((range k).image v) ((bits m).image v))) ↔
    ∀ N ∈ ((range k).image v).powerset, v 0 ∉ N →
      ¬ Good (signed ((range k).image v) N) := by
  constructor
  · intro test N i ne
    obtain ⟨a,s,rfl⟩ := subset_image_iff.mp (mem_powerset.mp i)
    have z : 0 ∉ a := fun p => ne (mem_image_of_mem v p)
    obtain ⟨m,l,o,rfl⟩ := (even_signs s).mp z
    exact test m l o
  · intro test m l o
    have sub := bits_range.mpr l
    apply test _ (mem_powerset.mpr (image_subset_image sub))
    intro eq
    obtain ⟨i,hi,e⟩ := mem_image.mp eq
    have z : i = 0 := j (sub hi) (mem_range.mpr h) e
    subst i
    simp [o] at hi


def table (S : Finset ℤ) (k : ℕ) (e : S.card = k) (i : ℕ) : ℤ :=
  if h : i < k then S.orderEmbOfFin e ⟨i,h⟩ else 0

theorem table_spec (e : S.card = k) :
    Set.InjOn (table S k e) (range k) ∧ (range k).image (table S k e) = S := by
  constructor
  · intro i hi j hj a
    have u := mem_range.mp hi
    have v := mem_range.mp hj
    simp only [table,dif_pos u,dif_pos v] at a
    exact congrArg Fin.val ((S.orderEmbOfFin e).injective a)
  · ext x
    rw [mem_image]
    constructor
    · rintro ⟨i,h,rfl⟩
      rw [table,dif_pos (mem_range.mp h)]
      exact orderEmbOfFin_mem _ _ _
    · intro h
      have t : x ∈ univ.image (S.orderEmbOfFin e) := by
        rwa [image_orderEmbOfFin_univ]
      obtain ⟨i,_,rfl⟩ := mem_image.mp t
      exact ⟨i,mem_range.mpr i.isLt,by simp [table]⟩

def WitnessTest (P : Finset ℤ) (k : ℕ) : Prop :=
  ∀ S ∈ P.powersetCard k, ∀ e : S.card = k,
    CutTest (table S k e) k ∨ ∀ m : ℕ, m < 2^k → m % 2 = 0 →
      ¬ Good (signed S ((bits m).image (table S k e)))

theorem witness_iff {P : Finset ℤ} (p : Positive P) (hk : 0 < k) :
    WitnessTest P k ↔ UpperTest P k := by
  have step (S : Finset ℤ) (i : S ∈ P.powersetCard k) (e : S.card = k) (n : S.Nonempty) :
      (CutTest (table S k e) k ∨ ∀ m : ℕ, m < 2^k → m % 2 = 0 →
        ¬ Good (signed S ((bits m).image (table S k e)))) ↔
      (OddCut S ∨ ∀ N ∈ S.powerset, S.min' n ∉ N → ¬ Good (signed S N)) := by
    obtain ⟨j,b⟩ := table_spec e
    have z := cut_iff j (by rw [b]; exact p.subset (mem_powersetCard.mp i).1)
    have g := signs_iff j hk
    rw [b] at z g
    have t : table S k e 0 = S.min' n := by
      rw [table,dif_pos hk,orderEmbOfFin_zero e hk]
    rw [t] at g
    exact or_congr z g
  constructor
  · intro test S i n
    exact (step S i (mem_powersetCard.mp i).2 n).mp (test S i _)
  · intro test S i e
    have n := card_pos.mp (hk.trans_eq e.symm)
    exact (step S i e n).mpr (test S i n)

theorem witness_bound_of_masks {P : Finset ℤ} (p : Positive P) (hk : 3 ≤ k)
    (test : WitnessTest P k) : h (2*P.card+1) < k :=
  upper_sound p hk ((witness_iff p (by omega)).mp test)

end A404152Lean.Mask

