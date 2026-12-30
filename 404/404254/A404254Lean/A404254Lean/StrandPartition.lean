import A404254Lean.StrandPiece

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G T : Graph} {s V W A B : Vertices} {a b x y z : ℕ}

theorem mergeIndep (l : T.indep A) (r : T.indep B)
    (off : ∀ x ∈ A, ∀ y ∈ B, ¬T.adj x y) : T.indep (A ∪ B) := by
  intro i mi j mj e
  rcases mem_union.mp mi with u|u <;> rcases mem_union.mp mj with v|v
  · exact l u v e
  · exact off i u j v e
  · exact off j v i u (T.symm e)
  · exact r u v e

theorem strandPartition {V : Vertices} (deg : ∀ i ∈ V, (G.compl.nbr V i).card ≤ 2)
    (t : ¬G.compl.tri V) (h : G.hits V 5) (n : V.card ≤ 10) :
    ∃ A B : Vertices, A ∪ B ⊆ V ∧ G.compl.indep A ∧ G.compl.indep B ∧
      V.card ≤ (A ∪ B).card + 1 ∧ (V.card < 7 → V.card ≤ (A ∪ B).card) := by
  by_cases m : V.Nonempty
  · obtain ⟨U,sub,i,j,p,off⟩ := strandPiece m deg
    obtain ⟨L,R,s',l,r,d⟩ := colorPiece p sub deg t h
    have sz := card_sdiff_of_subset sub
    have pos := card_pos.mpr (show U.Nonempty from ⟨i,p.tips.1⟩)
    have small := card_le_card sub
    have less : (V \ U).card < V.card := by omega
    have deg' : ∀ i ∈ V \ U, (G.compl.nbr (V \ U) i).card ≤ 2 := by
      intro k mk
      apply le_trans _ (deg k (mem_sdiff.mp mk).1)
      exact card_le_card (fun _ mu =>
        mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp mu).1).1,(mem_filter.mp mu).2⟩)
    obtain ⟨P,Q,m',a',b',f,g⟩ := strandPartition (V := V \ U) deg'
      (fun tr => t (tri_mono sdiff_subset tr)) (hits_sub sdiff_subset h) (by omega)
    have dis : Disjoint (L ∪ R) (P ∪ Q) := disjoint_left.mpr
      (fun _ x y => (mem_sdiff.mp (m' y)).2 (s' x))
    have eq : L ∪ P ∪ (R ∪ Q) = L ∪ R ∪ (P ∪ Q) := by
      ext k
      simp only [mem_union]
      tauto
    refine ⟨L ∪ P,R ∪ Q,?_,mergeIndep l a' ?_,mergeIndep r b' ?_,?_⟩
    · rw [eq]
      exact union_subset (Subset.trans s' sub) (Subset.trans m' sdiff_subset)
    · exact fun x mx y my => off x (s' (mem_union_left _ mx)) y (m' (mem_union_left _ my))
    · exact fun x mx y my => off x (s' (mem_union_right _ mx)) y (m' (mem_union_right _ my))
    · rw [eq,card_union_of_disjoint dis]
      rcases d with k|⟨k,w⟩
      · rw [k]
        omega
      · omega
  · rw [not_nonempty_iff_eq_empty.mp m]
    exact ⟨∅,∅,by simp [indep]⟩
termination_by V.card

end A404254Lean.Graph
