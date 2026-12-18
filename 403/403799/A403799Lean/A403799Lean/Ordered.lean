import A403799Lean.RootedSearch
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin

/-! The missing vertices order the candidate colours in check_rooted_n14_k12.
A successful branch can stop at eight even if a ninth choice is available. -/
namespace A403799
open Finset

def need14 (depth : ℕ) := if depth < 8 then 8 - depth else 1

/-- D indexes the candidates already selected. The three disjointness
checks refer to separate masks for cherries, bases and missing points. -/
inductive Walk14 (P : Family) (M : PairSet 14) (A : Fin 12 → Family)
    (v : Fin 12 → Fin 14) : Finset (Fin 12) → ℕ → Prop
  | eight {D : Finset (Fin 12)} {start} (depth : D.card = 8) (tail : MatchTail P M D A) :
      Walk14 P M A v D start
  | nine {D : Finset (Fin 12)} {start} (depth : D.card = 9) : Walk14 P M A v D start
  | step {D : Finset (Fin 12)} {start i} (depth : D.card < 9)
      (go : D.card = 8 → ¬ MatchTail P M D A)
      (lo : start ≤ (v i).val) (hi : (v i).val ≤ 14 - need14 D.card)
      (fresh : i ∉ D) (miss : v i ∉ D.image v)
      (cand : A i ⊆ P ∧ (A i).card = 3 ∧
        Set.PairwiseDisjoint (↑(A i) : Set (PairSet 14)) support ∧
        (inner P (A i)).card = 2 ∧ ∀ p ∈ inner P (A i), v i ∈ support p)
      (ch : Disjoint (A i) (D.biUnion A))
      (ba : Disjoint (inner P (A i)) (D.biUnion fun j => inner P (A j)))
      (ok : ∀ p ∈ P, p ∉ (insert i D).biUnion (fun j => inner P (A j)) →
        ¬ support p ⊆ (insert i D).image v)
      (next : Walk14 P M A v (insert i D) ((v i).val + 1)) : Walk14 P M A v D start

def Ordered14 (P : Family) (M : PairSet 14) := ∃ A v, Walk14 P M A v ∅ 0

theorem order_candidates {P M} (h : Survives14 P M) : Ordered14 P M := by
  classical
  obtain ⟨S,A,v,stop,cand,inj,ch,ba,ok⟩ := h
  refine ⟨A,v,?_⟩
  suffices ∀ n (D : Finset (Fin 12)) start, D ⊆ S → (S \ D).card = n →
      (∀ j ∈ S \ D, start ≤ (v j).val) → Walk14 P M A v D start from
    this _ ∅ 0 (empty_subset _) rfl (fun _ _ => Nat.zero_le _)
  intro n
  induction n with
  | zero =>
    intro D start sub sz _
    have eq := eq_of_subset_of_card_le sub (by have := card_sdiff_of_subset sub; omega)
    subst D
    rcases stop with nine|⟨eight,t⟩
    · exact .nine nine
    · exact .eight eight t
  | succ n ih =>
    intro D start sub sz low
    by_cases early : D.card = 8 ∧ MatchTail P M D A
    · exact .eight early.1 early.2
    obtain ⟨i,hi,least⟩ := exists_min_image (S \ D) v (card_pos.mp (by omega))
    obtain ⟨si,di⟩ := mem_sdiff.mp hi
    have ext := insert_subset si sub
    have size := card_sdiff_of_subset sub
    have count : S.card = 8 ∨ S.card = 9 := stop.elim Or.inr (fun h => Or.inl h.1)
    have cap : (S \ D).card ≤ 14 - (v i).val := by
      have le : (S \ D).image v ⊆ Ici (v i) := image_subset_iff.mpr
        (fun j hj => mem_Ici.mpr (least j hj))
      have c := card_le_card le
      rw [card_image_iff.mpr (inj.mono (show (↑(S \ D) : Set (Fin 12)) ⊆ ↑S from
        fun _ h => (mem_sdiff.mp h).1)),Fin.card_Ici] at c
      exact c
    refine .step (by omega) (fun e t => early ⟨e,t⟩) (low i hi)
      (by unfold need14; split <;> omega) di ?_ (cand i si) ?_ ?_ (ok _ ext) ?_
    · rintro hit
      obtain ⟨j,hj,eq⟩ := mem_image.mp hit
      exact di (inj (sub hj) si eq ▸ hj)
    · apply disjoint_left.mpr
      intro p hp hit
      obtain ⟨j,hj,hp'⟩ := mem_biUnion.mp hit
      exact disjoint_left.mp (ch si (sub hj) (by rintro rfl; contradiction)) hp hp'
    · apply disjoint_left.mpr
      intro p hp hit
      obtain ⟨j,hj,hp'⟩ := mem_biUnion.mp hit
      exact disjoint_left.mp (ba si (sub hj) (by rintro rfl; contradiction)) hp hp'
    · apply ih _ _ ext
      · rw [card_sdiff_of_subset ext,card_insert_of_notMem di]; omega
      intro j hj
      obtain ⟨sj,out⟩ := mem_sdiff.mp hj
      have ne : v i ≠ v j := fun e => out (mem_insert.mpr (.inl (inj si sj e).symm))
      exact Nat.succ_le_of_lt (show v i < v j from lt_of_le_of_ne
        (least j (mem_sdiff.mpr ⟨sj,fun h => out (mem_insert_of_mem h)⟩)) ne)

end A403799
