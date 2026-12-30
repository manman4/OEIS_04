import A404254Lean.Definitions

/-! Basic reductions shared by the order bounds and the extension search. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical

variable {G : Graph} {s t : Vertices} {a b c : ℕ}

theorem flip : G.adj a b ↔ G.adj b a := ⟨G.symm,G.symm⟩

theorem triple_card (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ({a,b,c} : Vertices).card = 3 := by simp [ab,ac,bc]

theorem tri_size (h : G.tri s) : 3 ≤ s.card := by
  obtain ⟨i,hi,j,hj,k,hk,x,y,z⟩ := h
  rw [← triple_card (ne x) (ne y) (ne z)]
  exact card_le_card (show ({i,j,k} : Vertices) ⊆ s by simp [Finset.insert_subset_iff,hi,hj,hk])

theorem indep_pair (h : ¬G.adj a b) : G.indep {a,b} := by
  intro i hi j hj
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · apply G.loop
  · exact h
  · exact fun e => h (G.symm e)
  · apply G.loop

theorem indep_single (G : Graph) (a : ℕ) : G.indep {a} := by
  intro i hi j hj
  rw [mem_singleton.mp hi,mem_singleton.mp hj]
  exact G.loop _

theorem indep_insert (hs : G.indep s) (h : ∀ i ∈ s, ¬G.adj a i) :
    G.indep (insert a s) := by
  intro i hi j hj
  rcases mem_insert.mp hi with rfl|si <;> rcases mem_insert.mp hj with rfl|sj
  · apply G.loop
  · exact h j sj
  · exact fun e => h i si (G.symm e)
  · exact hs si sj

theorem no_tri_union (hs : G.indep s) (ht : G.indep t) : ¬G.tri (s ∪ t) := by
  rintro ⟨i,hi,j,hj,k,hk,x,y,z⟩
  rcases mem_union.mp hi with hi|hi <;>
    rcases mem_union.mp hj with hj|hj <;>
    rcases mem_union.mp hk with hk|hk
  all_goals first | exact hs hi hj x | exact hs hi hk y | exact hs hj hk z |
    exact ht hi hj x | exact ht hi hk y | exact ht hj hk z

theorem card_nbr_add_miss (G : Graph) (ha : a ∈ s) :
    (G.nbr s a).card + (G.miss s a).card + 1 = s.card := by
  have eq : G.miss s a = (s.filter (fun i => ¬G.adj a i)).erase a := by
    ext i
    simp [miss,and_left_comm]
  have hm : a ∈ s.filter (fun i => ¬G.adj a i) := mem_filter.mpr ⟨ha,G.loop a⟩
  rw [eq, Nat.add_assoc,card_erase_add_one hm]
  exact card_filter_add_card_filter_not _

theorem indep_nbr (h : ¬G.tri s) (ha : a ∈ s) : G.indep (G.nbr s a) := by
  intro i hi j hj e
  obtain ⟨si,ai⟩ := mem_filter.mp hi
  obtain ⟨sj,aj⟩ := mem_filter.mp hj
  exact h ⟨a,ha,i,si,j,sj,ai,aj,e⟩

theorem miss_indep_extend (ht : t ⊆ G.miss s a) (it : G.indep t) :
    G.indep (insert a t) :=
  indep_insert it fun _ hi => (mem_filter.mp (ht hi)).2.2

theorem miss_excludes (ht : t ⊆ G.miss s a) : a ∉ t :=
  fun ha => (mem_filter.mp (ht ha)).2.1 rfl

theorem exists_nonedge {k : ℕ} (h : G.free s k) (hc : k ≤ s.card) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ¬G.adj i j := by
  by_contra! H
  exact (h s (Subset.refl s) (fun _ hi _ hj n => H _ hi _ hj n)).not_ge hc

theorem clique_tri (h : G.clique s) (hc : 3 ≤ s.card) : G.tri s := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
  have ei := card_erase_add_one hi
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < (s.erase i).card)
  have ej := card_erase_add_one hj
  obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0 < ((s.erase i).erase j).card)
  obtain ⟨kj,ki⟩ := mem_erase.mp hk
  obtain ⟨ki,ks⟩ := mem_erase.mp ki
  obtain ⟨ji,js⟩ := mem_erase.mp hj
  exact ⟨k,ks,j,js,i,hi,h ks js kj,h ks hi ki,h js hi ji⟩

theorem free_three_iff : G.free s 3 ↔ ¬G.tri s := by
  constructor
  · intro h t
    obtain ⟨i,hi,j,hj,k,hk,x,y,z⟩ := t
    have hc : G.clique {i,j,k} := by
      intro u hu v hv n
      simp only [mem_insert,mem_singleton] at hu hv
      have := G.symm x
      have := G.symm y
      have := G.symm z
      grind
    exact (h _ (show ({i,j,k} : Vertices) ⊆ s by simp [Finset.insert_subset_iff,hi,hj,hk]) hc).ne (triple_card (ne x) (ne y) (ne z))
  · exact fun h _ ht c => lt_of_not_ge fun e => h (tri_mono ht (clique_tri c e))

end A404254Lean.Graph
