import A404254Lean.Center

/-! Degree constraints imposed by the vertices missing the centre. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t : Vertices} {v x d : ℕ}

def degreeLE (G : Graph) (s : Vertices) (d : ℕ) :=
  ∀ i ∈ s, (G.nbr s i).card ≤ d

theorem clique_of_one (h : G.alphaLE s 1) : G.clique s := by
  intro i hi j hj n
  by_contra a
  have := h {i,j} (insert_subset hi (singleton_subset_iff.mpr hj)) (indep_pair a)
  simp [n] at this

theorem miss_budget (a : G.alphaLE s 3) (f : G.free s 5) (hv : v ∈ s)
    (hx : x ∈ G.miss s v) :
    G.alphaLE (G.miss s v) 2 ∧ G.clique (G.miss (G.miss s v) x) ∧
    (G.miss (G.miss s v) x).card ≤ 4 ∧
    (G.miss s v).card - 5 ≤ (G.nbr (G.miss s v) x).card := by
  have i := miss_alpha (k:=2) a hv
  have c := clique_of_one (miss_alpha (k:=1) i hx)
  have b := f _ (Subset.trans (G.miss_subset _ x) (G.miss_subset s v)) c
  have := G.card_nbr_add_miss hx
  exact ⟨i,c,by omega,by omega⟩

theorem limited_degree (a : G.alphaLE s 3) (f : G.free s 5) (hv : v ∈ s)
    (hx : x ∈ G.miss s v) (m : G.degreeLE s d) :
    (G.nbr (G.nbr s v) x).card + ((G.miss s v).card - 5) ≤ d := by
  have b := (miss_budget a f hv hx).2.2.2
  have sub : G.nbr (G.nbr s v) x ∪ G.nbr (G.miss s v) x ⊆ G.nbr s x := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_filter.mpr ⟨G.nbr_subset s v (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    · exact mem_filter.mpr ⟨G.miss_subset s v (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have z : Disjoint (G.nbr (G.nbr s v) x) (G.nbr (G.miss s v) x) :=
    disjoint_left.mpr fun _ hi hj =>
      (mem_filter.mp (mem_filter.mp hj).1).2.2 (mem_filter.mp (mem_filter.mp hi).1).2
  have e := (card_le_card sub).trans (m x (G.miss_subset s v hx))
  rw [card_union_of_disjoint z] at e
  omega

theorem saturated (m : G.degreeLE s d) (h : t ⊆ s) (hx : x ∈ s) (out : x ∉ t)
    {i : ℕ} (hi : i ∈ t) (u : (G.nbr t i).card = d) : ¬G.adj x i := by
  intro e
  have sub : insert x (G.nbr t i) ⊆ G.nbr s i :=
    insert_subset (mem_filter.mpr ⟨hx,G.symm e⟩) (fun _ b =>
      mem_filter.mpr ⟨h (mem_filter.mp b).1,(mem_filter.mp b).2⟩)
  have b := (card_le_card sub).trans (m _ (h hi))
  rw [card_insert_of_notMem (fun hx' => out (G.nbr_subset t i hx')),u] at b
  omega

theorem extension_degree (m : G.degreeLE t d) (out : x ∉ t)
    (b : (G.nbr t x).card ≤ d)
    (e : ∀ i ∈ t, (G.nbr t i).card = d → ¬G.adj x i) :
    G.degreeLE (insert x t) d := by
  intro i hi
  rcases mem_insert.mp hi with rfl|h
  · simpa [nbr,filter_insert,G.loop] using b
  · have u := m i h
    by_cases a : G.adj i x
    · have q : (G.nbr t i).card < d := lt_of_le_of_ne u (fun eq => e i h eq (G.symm a))
      have sub : G.nbr (insert x t) i ⊆ insert x (G.nbr t i) := by
        intro j hj
        obtain ⟨r,k⟩ := mem_filter.mp hj
        exact mem_insert.mpr ((mem_insert.mp r).imp_right fun p => mem_filter.mpr ⟨p,k⟩)
      have := card_le_card sub
      rw [card_insert_of_notMem (fun a' => out (G.nbr_subset t i a'))] at this
      omega
    · simpa [nbr,filter_insert,a] using u

theorem add_missed_vertex (a : G.admissible s) (hv : v ∉ s)
    (hx : x ∉ insert v s) (e : G.nbr s v = s) (n : ¬G.adj x v)
    (d : ¬G.compl.tri (s \ G.nbr s x))
    (q : ∀ u ⊆ s, u.card = 6 → ¬G.tri u → G.hasEdge (u ∩ G.nbr s x))
    (b : (G.nbr s x).card + (17 - s.card - 5) ≤ s.card)
    (full : ∀ i ∈ s, (G.nbr (insert v s) i).card = s.card → ¬G.adj x i) :
    G.free (insert x (insert v s)) 5 ∧ G.alphaLE (insert x (insert v s)) 3 ∧
    G.hits (insert x (insert v s)) 7 ∧ G.degreeLE (insert x (insert v s)) s.card := by
  have ne' : x ≠ v := fun h => hx (mem_insert.mpr (.inl h))
  have u : x ∉ s := fun h => hx (mem_insert_of_mem h)
  have eq : G.nbr (insert x s) v = s := by
    have r : ¬G.adj v x := fun h => n (G.symm h)
    simpa [nbr,filter_insert,r] using e
  have c := one_center a u (show v ∉ insert x s by simp [ne'.symm,hv]) eq d q
  rw [insert_comm v x] at c
  refine ⟨c.1,c.2.1,c.2.2,extension_degree (center_initial a hv e).2.2.2 hx ?_ ?_⟩
  · have r : (G.nbr s x).card ≤ s.card := by omega
    simpa [nbr,filter_insert,n] using r
  · intro i hi f
    rcases mem_insert.mp hi with rfl|h
    · exact n
    · exact full i h f

end A404254Lean.Graph
