import A401266Lean.LinkPaths

/-! Each component admits common independent sides. For a union of links these sides allow both roots to be adjoined to any independent subset. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LinkComponents
variable {E M N : Family} {C A W : Points} {a b c d : ℕ}

theorem Component.split (k : Component V (M ∪ N) C) (m : PairsOn V M) (n : PairsOn V N) :
    ∃ A B : Points, A ∪ B = C ∧ Disjoint A B ∧
      Free M A ∧ Free M B ∧ Free N A ∧ Free N B := by
  let z := C.max' k.nonempty + 1
  have nz : z ∉ C := fun hz => Nat.not_succ_le_self _ (le_max' C z hz)
  let D := if C.card % 2 = 0 then C else insert z C
  have sub : C ⊆ D := by unfold D; split <;> simp
  have even : D.card % 2 = 0 := by
    unfold D
    split
    · assumption
    rw [card_insert_of_notMem nz]
    omega
  have lift {R : Family} (r : PairsOn V R) : PairsOn D (restrict R C) :=
    ⟨fun p hp => ((pieces r C).sub p hp).trans sub,(pieces r C).size,(pieces r C).sep⟩
  obtain ⟨A,B,e,d,_,f,g,i,j⟩ := (lift m).bisect (lift n) even
  refine ⟨A ∩ C,B ∩ C,?_,d.mono inter_subset_left inter_subset_left,
    (free_restrict inter_subset_right).mp (f.subset inter_subset_left),
    (free_restrict inter_subset_right).mp (g.subset inter_subset_left),
    (free_restrict inter_subset_right).mp (i.subset inter_subset_left),
    (free_restrict inter_subset_right).mp (j.subset inter_subset_left)⟩
  rw [← union_inter_distrib_right,e,inter_eq_right.mpr sub]

theorem systems (h : System V H) (hu : ({a,b} : Points) ∈ unused H V)
    (w : W = V \ {a,b}) :
    PairsOn W (row H W a) ∧ PairsOn W (row H W b) ∧ Disjoint (row H W a) (row H W b) := by
  have na : a ∉ W := by simp [w]
  have nb : b ∉ W := by simp [w]
  have ne : a ≠ b := by
    have hs := (mem_powersetCard.mp (mem_filter.mp hu).1).2
    rintro rfl
    simp at hs
  exact ⟨h.row_pairs na,h.row_pairs nb,h.rows_disjoint na ne⟩

theorem link_components (h : System V H) (hu : ({a,b} : Points) ∈ unused H V)
    (w : W = V \ {a,b}) (hx : x ∈ W) :
    ∃ C, Component W (row H W a ∪ row H W b) C ∧ x ∈ C ∧
      Shape C (row H W a) (row H W b) ∧
      ∃ A B : Points, A ∪ B = C ∧ Disjoint A B ∧
      Free (row H W a) A ∧ Free (row H W a) B ∧ Free (row H W b) A ∧ Free (row H W b) B ∧
      ∀ T, (T ⊆ A ∨ T ⊆ B) → Free H T → Free H (insert a (insert b T)) := by
  obtain ⟨m,n,_⟩ := systems h hu w
  obtain ⟨C,k,xc⟩ := exists_component (E := row H W a ∪ row H W b)
    (fun p hp => (mem_union.mp hp).elim (m.sub p) (n.sub p)) hx
  obtain ⟨A,B,e,d,f,g,i,j⟩ := k.split m n
  refine ⟨C,k,xc,k.shape m n,A,B,e,d,f,g,i,j,?_⟩
  intro T ht fr
  have tw : T ⊆ W := by
    apply Subset.trans _ k.sub
    rw [← e]
    exact ht.elim (fun s => s.trans subset_union_left) (fun s => s.trans subset_union_right)
  exact h.unused_extend hu tw fr (ht.elim f.subset g.subset) (ht.elim i.subset j.subset)

end LinkComponents

end A401266Lean
