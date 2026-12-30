import A404254Lean.ExtendTests

/-! Tests cached for subsets of the neighbourhood in the extension search. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t : Vertices} {v : ℕ}

theorem scan_step (G : Graph) (hv : v ∈ s) :
    (G.hasEdge s ↔ (G.nbr s v).Nonempty ∨ G.hasEdge (s.erase v)) ∧
    (G.tri s ↔ G.hasEdge (G.nbr s v) ∨ G.tri (s.erase v)) ∧
    (s.erase v).card < s.card := by
  have e : G.nbr (s.erase v) v = G.nbr s v := by
    ext i
    by_cases h : i = v
    · subst i
      simp [nbr,G.loop]
    · simp [nbr,h]
  have a := edge_insert_iff (G:=G) (s:=s.erase v) (v:=v)
  have b := tri_insert_iff (G:=G) (s:=s.erase v) (v:=v)
  rw [insert_erase hv,e,or_comm] at a b
  exact ⟨a,b,card_erase_lt_of_mem hv⟩

theorem indep_no_edge : G.indep s ↔ ¬G.hasEdge s := by
  simp only [indep,hasEdge,not_exists,not_and]

theorem initial_empty (G : Graph) : G.indep ∅ ∧ ¬G.tri ∅ ∧ ¬G.compl.tri ∅ :=
  ⟨indep_no_edge.mpr (tests_empty G).1,(tests_empty G).2⟩

theorem initial_update (G : Graph) (v : ℕ) (s : Vertices) :
    (G.indep (insert v s) ↔ G.indep s ∧ ¬(G.nbr s v).Nonempty) ∧
    (G.tri (insert v s) ↔ G.tri s ∨ ¬G.indep (G.nbr s v)) := by
  simp only [indep_no_edge,edge_insert_iff,not_or,tri_insert_iff,not_not,and_self]

theorem three_recurrence : G.compl.tri s ↔
    (G.indep s ∧ s.card = 3) ∨ ∃ v ∈ s, G.compl.tri (s.erase v) := by
  constructor
  · intro h
    obtain ⟨t,ht,c,i⟩ := indep_triple_iff.mp h
    by_cases e : s.card = 3
    · have eq := eq_of_subset_of_card_le ht (by omega)
      exact .inl ⟨eq ▸ i,e⟩
    · have d := card_le_card ht
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (s \ t).card by rw [card_sdiff_of_subset ht]; omega)
      obtain ⟨x,y⟩ := mem_sdiff.mp hv
      refine .inr ⟨v,x,indep_triple_iff.mpr ⟨t,?_,c,i⟩⟩
      exact fun _ m => mem_erase.mpr ⟨fun h => y (h ▸ m),ht m⟩
  · rintro (⟨i,c⟩|⟨v,_,h⟩)
    · exact indep_triple_iff.mpr ⟨s,Subset.rfl,c,i⟩
    · exact tri_mono (erase_subset v s) h

theorem table_thin (G : Graph) (s t : Vertices) (k : ℕ) :
    t ∈ (s.powerset.filter fun u => ¬G.tri u ∧ u.card = k) ↔
      t ⊆ s ∧ ¬G.tri t ∧ t.card = k := by simp

end A404254Lean.Graph
