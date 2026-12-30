import A404254Lean.Strand

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G T : Graph} {s V W A B : Vertices} {a b x y z : ℕ}


namespace Strand

theorem openColor (p : Strand T W a b) (sub : W ⊆ V)
    (deg : ∀ i ∈ V, (T.nbr V i).card ≤ 2)
    (my : y ∈ V) (off : y ∉ W) (e : T.adj a y) :
    ∃ A B : Vertices, A ∪ B = W ∧ T.indep A ∧ T.indep B ∧ a ∉ B ∧
      (W.card % 2 = 1 → b ∉ B) ∧ (W.card % 2 = 0 → b ∉ A) := by
  induction p generalizing y with
  | single i =>
    exact ⟨{i},∅,by simp,T.indep_single _,by simp [indep],by simp,by simp,by simp⟩
  | @step s i j k o f q ih =>
    have mk := sub (mem_insert_self ..)
    have ss := Subset.trans (subset_insert k s) sub
    obtain ⟨L,R,r,l,t',d,h,g⟩ := ih ss mk o (T.symm f)
    have ro : k ∉ L := fun m => o (r ▸ mem_union_left R m)
    have only : ∀ w ∈ R, ¬T.adj k w := by
      intro w mw ew
      have m : w ∈ s := r ▸ mem_union_right L mw
      have yi : y ≠ i := fun eq => off (mem_insert_of_mem (eq.symm ▸ q.tips.1))
      have yw : y ≠ w := fun eq => off (mem_insert_of_mem (eq.symm ▸ m))
      have iw : i ≠ w := fun eq => d (eq.symm ▸ mw)
      have sm : ({y,i,w} : Vertices) ⊆ T.nbr V k := by
        simp [insert_subset_iff,nbr,my,e,ss q.tips.1,f,ss m,ew]
      have le := (card_le_card sm).trans (deg k mk)
      rw [triple_card yi yw iw] at le
      omega
    refine ⟨insert k R,L,by rw [insert_union,union_comm,r],indep_insert t' only,l,ro,?_,?_⟩
    · rw [card_insert_of_notMem o]
      exact fun _ => g (by omega)
    · rw [card_insert_of_notMem o]
      intro _
      have jk : j ≠ k := fun eq => o (eq ▸ q.tips.2)
      simp [jk,h (by omega)]

theorem closedPath (p : Strand T W a b) (sub : W ⊆ V)
    (deg : ∀ i ∈ V, (T.nbr V i).card ≤ 2)
    (ok : W.card % 2 = 0 ∨ ¬T.adj a b) :
    ∃ A B : Vertices, A ∪ B = W ∧ T.indep A ∧ T.indep B := by
  cases p with
  | single => exact ⟨{a},∅,by simp,T.indep_single _,by simp [indep]⟩
  | @step s i _ _ o e q =>

    have mk := sub (mem_insert_self ..)
    have ss := Subset.trans (subset_insert a s) sub
    obtain ⟨L,R,r,l,t',d,h,_⟩ := q.openColor ss deg mk o (T.symm e)
    have only : ∀ w ∈ R, ¬T.adj a w := by
      intro w mw ew
      have m : w ∈ s := r ▸ mem_union_right L mw
      rcases q.strandSaturated ss deg m mk o (T.symm ew) with eq|eq
      · exact d (eq ▸ mw)
      · subst w
        rw [card_insert_of_notMem o] at ok
        have := ok.resolve_right (not_not.mpr ew)
        exact h (by omega) mw
    exact ⟨insert a R,L,by rw [insert_union,union_comm,r],indep_insert t' only,l⟩

end Strand
end A404254Lean.Graph
