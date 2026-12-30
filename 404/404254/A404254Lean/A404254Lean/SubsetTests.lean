import A404254Lean.AddVertex

/-! Subset recurrences for edges, triangles and independent triples. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {s t : Vertices} {G : Graph} {v k : ℕ}

def hasEdge (G : Graph) (s : Vertices) := ∃ i ∈ s, ∃ j ∈ s, G.adj i j

theorem tests_empty (G : Graph) : ¬G.hasEdge ∅ ∧ ¬G.tri ∅ ∧ ¬G.compl.tri ∅ := by
  simp [hasEdge,tri]

theorem free_insert_iff : G.free (insert v s) (k+1) ↔
    G.free s (k+1) ∧ G.free (G.nbr s v) k := by
  constructor
  · intro h
    have a := nbr_free (mem_insert_self v s) h
    exact ⟨free_sub (subset_insert ..) h, free_sub (fun _ hi =>
      mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩) a⟩
  · rintro ⟨h,b⟩ t ht c
    by_cases m : v ∈ t
    · have u : t.erase v ⊆ G.nbr s v := by
        intro x hx
        obtain ⟨ne',mem⟩ := mem_erase.mp hx
        exact mem_filter.mpr ⟨(mem_insert.mp (ht mem)).resolve_left ne',c m mem ne'.symm⟩
      have := b _ u (clique_sub (erase_subset ..) c)
      rw [card_erase_of_mem m] at this
      omega
    · exact h t (fun i hi => (mem_insert.mp (ht hi)).resolve_left (fun e => m (e ▸ hi))) c

theorem free_two_iff : G.free s 2 ↔ ¬G.hasEdge s := by
  constructor
  · rintro h ⟨x,hx,y,hy,e⟩
    have c : G.clique {x,y} := by
      intro i hi j hj n
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact absurd rfl n
      · exact e
      · exact G.symm e
      · exact absurd rfl n
    have b := h _ (insert_subset hx (singleton_subset_iff.mpr hy)) c
    simp [ne e] at b
  · intro h t ht c
    exact Nat.lt_succ_of_le (card_le_one.mpr fun x hx y hy =>
      Classical.byContradiction fun n => h ⟨x,ht hx,y,ht hy,c hx hy n⟩)

theorem edge_insert_iff : G.hasEdge (insert v s) ↔ G.hasEdge s ∨ (G.nbr s v).Nonempty := by
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    rcases mem_insert.mp hx with rfl|h1 <;> rcases mem_insert.mp hy with rfl|h2
    · exact absurd e (G.loop _)
    · exact .inr ⟨y,mem_filter.mpr ⟨h2,e⟩⟩
    · exact .inr ⟨x,mem_filter.mpr ⟨h1,G.symm e⟩⟩
    · exact .inl ⟨x,h1,y,h2,e⟩
  · rintro (⟨x,hx,y,hy,e⟩|⟨x,hx⟩)
    · exact ⟨x,mem_insert_of_mem hx,y,mem_insert_of_mem hy,e⟩
    · exact ⟨v,mem_insert_self ..,x,mem_insert_of_mem (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

theorem tri_insert_iff : G.tri (insert v s) ↔ G.tri s ∨ G.hasEdge (G.nbr s v) := by
  apply not_iff_not.mp
  rw [← free_three_iff,free_insert_iff,free_three_iff,free_two_iff,not_or]

theorem comp_nbr_eq (hv : v ∉ s) : G.compl.nbr s v = s \ G.nbr s v := by
  ext i
  by_cases hi : i ∈ s
  · have a : v ≠ i := fun e => hv (e.symm ▸ hi)
    simp [nbr,compl,hi,a]
  · simp [nbr,hi]

theorem indep_triple_insert (hv : v ∉ s) : G.compl.tri (insert v s) ↔
    G.compl.tri s ∨ G.compl.hasEdge (s \ G.nbr s v) := by
  rw [tri_insert_iff,comp_nbr_eq hv]

theorem indep_triple_iff :
    G.compl.tri s ↔ ∃ t ⊆ s, t.card = 3 ∧ G.indep t := by
  apply not_iff_not.mp
  rw [← free_three_iff,free_iff]
  simp only [clique_compl_iff]

theorem edge_ordered : G.hasEdge s ↔ ∃ i ∈ s, ∃ j ∈ s, i < j ∧ G.adj i j := by
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    rcases lt_or_gt_of_ne (ne e) with h|h
    · exact ⟨x,hx,y,hy,h,e⟩
    · exact ⟨y,hy,x,hx,h,G.symm e⟩
  · rintro ⟨x,hx,y,hy,_,e⟩
    exact ⟨x,hx,y,hy,e⟩

theorem smaller_masks (hv : v ∉ s) (G : Graph) :
    s.card < (insert v s).card ∧ (G.nbr s v).card < (insert v s).card ∧
    (s \ G.nbr s v).card < (insert v s).card := by
  have := card_le_card (G.nbr_subset s v)
  have := card_le_card (sdiff_subset (s:=s) (t:=G.nbr s v))
  rw [card_insert_of_notMem hv]
  omega

end A404254Lean.Graph
