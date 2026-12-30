import A404254Lean.PairCoverage

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

def poolValid (G : Graph) (u s : Vertices) : Prop :=
  ¬G.tri u ∧ ∀ i ∈ s, i ∉ u ∧ ¬G.tri (insert i u)

def possible (G : Graph) (u s : Vertices) (k : ℕ) : Prop :=
  ∃ w ⊆ s, w.card = k ∧ ¬G.tri (w ∪ u)

theorem possible_size (h : G.possible u s k) : k ≤ s.card := by
  obtain ⟨w,b,c,_⟩ := h
  exact c ▸ card_le_card b

theorem possible_one (a : G.poolValid u s) : G.possible u s 1 ↔ s.Nonempty := by
  constructor
  · intro h
    exact card_pos.mp (possible_size h)
  · rintro ⟨i,hi⟩
    exact ⟨{i},singleton_subset_iff.mpr hi,card_singleton _,by simpa using (a.2 i hi).2⟩

def conflicts (G : Graph) (u : Vertices) (x y : ℕ) : Prop :=
  G.adj x y ∧ (G.nbr u x ∩ G.nbr u y).Nonempty

theorem conflict_test (a : ¬G.tri (insert x u)) (b : ¬G.tri (insert y u)) :
    G.tri (insert y (insert x u)) ↔ G.conflicts u x y := by
  rw [insert_comm,pair_triangle,conflicts]
  rw [tri_insert_iff] at a b
  tauto

noncomputable def nextPool (G : Graph) (u s : Vertices) (x : ℕ) :=
  s.filter (fun i => x < i ∧ ¬G.conflicts u x i)

theorem nextPool_valid (a : G.poolValid u s) (m : x ∈ s) :
    G.poolValid (insert x u) (G.nextPool u s x) := by
  refine ⟨(a.2 x m).2,?_⟩
  intro i hi
  obtain ⟨mem,l,b⟩ := mem_filter.mp hi
  exact ⟨by simp [l.ne.symm,(a.2 i mem).1],
    fun h => b ((conflict_test (a.2 x m).2 (a.2 i mem).2).mp h)⟩

theorem nextPool_masks (G : Graph) (u s : Vertices) (x : ℕ) :
    let p := s.filter (fun i => x < i)
    G.nextPool u s x = (p \ G.nbr p x) ∪
      (G.nbr p x \ (G.nbr u x).biUnion (fun j => G.nbr p j)) := by
  intro p
  ext i
  have h : i ∈ (G.nbr u x).biUnion (fun j => G.nbr p j) ↔
      i ∈ p ∧ (G.nbr u x ∩ G.nbr u i).Nonempty := by
    rw [mem_biUnion]
    constructor
    · rintro ⟨j,hj,e⟩
      obtain ⟨m,b⟩ := mem_filter.mp e
      exact ⟨m,j,mem_inter.mpr ⟨hj,mem_filter.mpr ⟨(mem_filter.mp hj).1,G.symm b⟩⟩⟩
    · rintro ⟨m,j,hj⟩
      obtain ⟨a,b⟩ := mem_inter.mp hj
      exact ⟨j,a,mem_filter.mpr ⟨m,G.symm (mem_filter.mp b).2⟩⟩
  rw [mem_union,mem_sdiff,mem_sdiff,h]
  simp only [nextPool,mem_filter,conflicts,nbr,p]
  tauto

end A404254Lean.Graph
