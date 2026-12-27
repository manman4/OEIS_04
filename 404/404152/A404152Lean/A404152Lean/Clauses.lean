import A404152Lean.Parity

/-! Equal-sum violations on positive sets can be encoded with disjoint
nonempty sides. This reduction does not apply to general signed inputs. -/
namespace A404152Lean
open Finset

variable {A B S T : Finset ℤ}

theorem sum_odd_count (A : Finset ℤ) : ∃ m : ℤ, A.sum id = ((odds A).card : ℤ) + 2*m := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp [odds]⟩
  | @insert x A hx ih =>
    obtain ⟨m,hm⟩ := ih
    rw [sum_insert hx,hm]
    unfold odds at *
    have ne : x ∉ A.filter (fun y => ¬ 2 ∣ y) := fun i => hx (mem_filter.mp i).1
    by_cases h : 2 ∣ x
    · rw [filter_insert,if_neg (not_not.mpr h),id_eq]
      exact ⟨x/2 + m,by omega⟩
    · rw [filter_insert,if_pos h,card_insert_of_notMem ne,id_eq]
      exact ⟨x/2 + m,by omega⟩

theorem equal_parity (e : S.sum id = T.sum id) :
    ((odds S).card + (odds T).card) % 2 = 0 := by
  obtain ⟨m,s⟩ := sum_odd_count S
  obtain ⟨n,t⟩ := sum_odd_count T
  omega

def Violation (A : Finset ℤ) : Prop :=
  ∃ S ∈ A.powerset, ∃ T ∈ (A \ S).powerset,
    T.Nonempty ∧ T.card < S.card ∧ ((odds S).card + (odds T).card) % 2 = 0 ∧
      S.sum id = T.sum id

private theorem split_sum (S T : Finset ℤ) :
    (S \ T).sum id + (S ∩ T).sum id = S.sum id := by
  rw [← sum_union (disjoint_sdiff_inter S T),sdiff_union_inter]

private theorem split_card (S T : Finset ℤ) :
    (S \ T).card + (S ∩ T).card = S.card := by
  rw [← card_union_of_disjoint (disjoint_sdiff_inter S T),sdiff_union_inter]

theorem cancel_sides (p : Positive A) (s : S ⊆ A) (t : T ⊆ A)
    (e : S.sum id = T.sum id) (l : T.card < S.card) : Violation A := by
  have u : S \ T ⊆ A := sdiff_subset.trans s
  have v : T \ S ⊆ A \ (S \ T) := by
    intro x i
    exact mem_sdiff.mpr ⟨t (mem_sdiff.mp i).1,
      fun j => (mem_sdiff.mp i).2 (mem_sdiff.mp j).1⟩
  have eq : (S \ T).sum id = (T \ S).sum id := by
    have a := split_sum S T
    have b := split_sum T S
    rw [inter_comm T S] at b
    omega
  have lt : (T \ S).card < (S \ T).card := by
    have a := split_card S T
    have b := split_card T S
    rw [inter_comm T S] at b
    omega
  have ne : (T \ S).Nonempty := by
    have pos := (p.subset u).sum_pos (card_pos.mp (by omega))
    rcases (T \ S).eq_empty_or_nonempty with z | nz
    · rw [z,sum_empty] at eq
      omega
    · exact nz
  exact ⟨_,mem_powerset.mpr u,_,mem_powerset.mpr v,ne,lt,equal_parity eq,eq⟩

theorem violation_iff (p : Positive A) : Violation A ↔ ¬ Good A := by
  constructor
  · rintro ⟨S,s,T,t,ne,lt,_,e⟩ g
    have c := g (mem_powerset.mp s) ((mem_powerset.mp t).trans sdiff_subset)
      (card_pos.mp (by omega)) ne e
    omega
  · intro bad
    by_contra no
    apply bad
    intro S T s t _ _ e
    exact le_antisymm (le_of_not_gt fun l => no (cancel_sides p s t e l))
      (le_of_not_gt fun l => no (cancel_sides p t s e.symm l))

def Clauses (A : Finset ℤ) (k : ℕ) : Prop :=
  ∀ S ∈ A.powersetCard k, Violation S

theorem clauses_iff (p : Positive A) (k : ℕ) : Clauses A k ↔ ¬ Has A k := by
  constructor
  · rintro h ⟨S,s,c,g⟩
    exact (violation_iff (p.subset s)).mp (h S (mem_powersetCard.mpr ⟨s,c⟩)) g
  · intro bad S i
    obtain ⟨s,c⟩ := mem_powersetCard.mp i
    exact (violation_iff (p.subset s)).mpr (fun g => bad ⟨S,s,c,g⟩)

theorem clauses_insert {x : ℤ} (k : ℕ) (old : Clauses A k) :
    Clauses (insert x A) k ↔
      ∀ S ∈ (insert x A).powersetCard k, x ∈ S → Violation S := by
  refine ⟨fun h S i _ => h S i,?_⟩
  intro new S i
  by_cases j : x ∈ S
  · exact new S i j
  obtain ⟨s,c⟩ := mem_powersetCard.mp i
  exact old S (mem_powersetCard.mpr ⟨fun y hy =>
    (mem_insert.mp (s hy)).resolve_left (fun e => j (e ▸ hy)),c⟩)

theorem Candidate.even_start (c : Candidate A) :
    Clauses (evens A) 5 ∧
    (∀ S ∈ A.powersetCard 6, (odds S).card ≤ 1 → Violation S) := by
  refine ⟨(clauses_iff (c.pos.subset (filter_subset _ _)) 5).mpr c.noFive,?_⟩
  intro S i o
  obtain ⟨s,b⟩ := mem_powersetCard.mp i
  exact (violation_iff (c.pos.subset s)).mpr (omit_five_even c.noFive s b o)

theorem Candidate.all_sixes (c : Candidate A) : Clauses A 6 :=
  (clauses_iff c.pos 6).mpr c.noSix

end A404152Lean
