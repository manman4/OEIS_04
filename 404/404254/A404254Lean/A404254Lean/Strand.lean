import A404254Lean.Ten

/-! A simple path in a graph of maximum degree at most two.
No interior vertex has a spare neighbour. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G T : Graph} {s V W A B : Vertices} {a b x y z : ℕ}

inductive Strand (T : Graph) : Vertices → ℕ → ℕ → Prop where
  | single (a : ℕ) : Strand T {a} a a
  | step {W : Vertices} {a b x : ℕ} (m : x ∉ W) (e : T.adj x a)
      (p : Strand T W a b) : Strand T (insert x W) x b

namespace Strand

theorem tips (p : Strand T W a b) : a ∈ W ∧ b ∈ W := by
  induction p with
  | single => simp
  | step _ _ _ ih => exact ⟨mem_insert_self ..,mem_insert_of_mem ih.2⟩

theorem backwards (p : Strand T W a b) : Strand T W b a := by
  suffices aux : ∀ {s : Vertices} {l r : ℕ}, Strand T s l r →
      ∀ {k' : ℕ}, k' ∉ s → T.adj k' r → Strand T (insert k' s) l k' by
    induction p with
    | single => exact .single _
    | step m e _ ih => exact aux ih m e
  intro s l r q
  induction q with
  | single l =>
    intro i m e
    rw [pair_comm]
    exact .step (by simpa [eq_comm] using m) (T.symm e) (.single _)
  | @step W l r x m e _ ih =>
    intro i mi f
    rw [mem_insert,not_or] at mi
    rw [insert_comm]
    exact .step (by simp [m,Ne.symm mi.1]) e (ih mi.2 f)

theorem strandNeighbor (p : Strand T W a b) (d : a ≠ b) :
    ∃ i ∈ W, T.adj a i := by
  cases p with
  | single => exact (d rfl).elim
  | step _ e r => exact ⟨_,mem_insert_of_mem r.tips.1,e⟩

theorem interior (p : Strand T W a b) (m : x ∈ W) (l : x ≠ a) (r : x ≠ b) :
    2 ≤ (T.nbr W x).card := by
  induction p with
  | single => exact (l (mem_singleton.mp m)).elim
  | @step s i j k off e q ih =>
    have ms := (mem_insert.mp m).resolve_left l
    by_cases d : x = i
    · subst x
      obtain ⟨w,mw,f⟩ := q.strandNeighbor r
      have ne' : k ≠ w := fun eq => off (eq.symm ▸ mw)
      have sub : ({k,w} : Vertices) ⊆ T.nbr (insert k s) i := by
        simp [insert_subset_iff,nbr,mw,T.symm e,f]
      exact (show ({k,w} : Vertices).card = 2 by simp [ne']).symm.le.trans (card_le_card sub)
    · exact (ih ms d r).trans (card_le_card (fun _ h =>
        mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp h).1,(mem_filter.mp h).2⟩))

theorem strandSaturated (p : Strand T W a b) (sub : W ⊆ V)
    (deg : ∀ i ∈ V, (T.nbr V i).card ≤ 2) (mx : x ∈ W) (my : y ∈ V)
    (off : y ∉ W) (e : T.adj x y) : x = a ∨ x = b := by
  by_contra! d
  have h := p.interior mx d.1 d.2
  have small : insert y (T.nbr W x) ⊆ T.nbr V x := insert_subset
    (mem_filter.mpr ⟨my,e⟩) (fun _ m => mem_filter.mpr ⟨sub (mem_filter.mp m).1,(mem_filter.mp m).2⟩)
  have k := (card_le_card small).trans (deg x (sub mx))
  rw [card_insert_of_notMem (show y ∉ T.nbr W x from fun w => off (mem_filter.mp w).1)] at k
  omega

end Strand
end A404254Lean.Graph
