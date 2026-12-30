import A404254Lean.Undo

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

theorem degree_at_insert (G : Graph) (h : x ∉ s) (i : ℕ) :
    (G.nbr (insert x s) i).card =
      (G.nbr s i).card + if G.adj x i then 1 else 0 := by
  have n : x ∉ G.nbr s i := fun m => h (G.nbr_subset s i m)
  by_cases a : G.adj x i
  · simp [nbr,filter_insert,G.symm a,a,card_insert_of_notMem (show x ∉ s.filter (G.adj i) from n)]
  · have b : ¬G.adj i x := fun e => a (G.symm e)
    simp [nbr,filter_insert,a,b]

theorem blocked_update (h : x ∉ s) (G : Graph) (d : ℕ) :
    (s.filter fun i => (G.nbr (insert x s) i).card = d) =
    (s.filter fun i => (G.nbr s i).card = d) ∪
    ((G.nbr s x).filter fun i => (G.nbr s i).card + 1 = d)
    ↔ ∀ i ∈ s, (G.nbr s i).card = d → ¬G.adj x i := by
  constructor
  · intro eq i hi f a
    have m := mem_filter.mp (eq.symm ▸ (show i ∈ (s.filter fun i => (G.nbr s i).card = d) ∪
        ((G.nbr s x).filter fun i => (G.nbr s i).card + 1 = d) from
          mem_union_left _ (mem_filter.mpr ⟨hi,f⟩)))
    simp [degree_at_insert G h,a,f] at m
  · intro q
    ext i
    simp only [mem_filter,mem_union,degree_at_insert G h]
    by_cases a : G.adj x i
    · have r : ¬(i ∈ s ∧ (G.nbr s i).card = d) := fun p => q i p.1 p.2 a
      rw [or_iff_right r]
      simp [a,nbr]
    · simp [a,nbr]

theorem pair_degrees (hx : x ∉ s) (hy : y ∉ s) (xy : x ≠ y)
    (a : G.degreeLE (insert x s) d) (b : G.degreeLE (insert y s) d) :
    G.degreeLE (insert y (insert x s)) d ↔
      (∀ i ∈ s, (G.nbr (insert x s) i).card = d → ¬G.adj y i) ∧
      (G.adj x y → (G.nbr s x).card < d ∧ (G.nbr s y).card < d) := by
  have n : y ∉ insert x s := by simp [xy.symm,hy]
  constructor
  · intro m
    refine ⟨fun i hi => saturated m (subset_insert ..) (mem_insert_self ..) n
      (mem_insert_of_mem hi),?_⟩
    intro e
    have p := m x (by simp)
    have q := m y (by simp)
    rw [degree_at_insert G n,degree_at_insert G hx,if_pos (G.symm e),if_neg (G.loop x)] at p
    rw [degree_at_insert G n,degree_at_insert G hx,if_pos e,if_neg (G.loop y)] at q
    omega
  · rintro ⟨h,e⟩
    apply extension_degree a n
    · rw [degree_at_insert G hx]
      by_cases l : G.adj x y
      · rw [if_pos l]
        exact (e l).2
      · simpa [l,degree_at_insert G hy,G.loop] using b y (mem_insert_self ..)
    · intro i hi v
      rcases mem_insert.mp hi with rfl|m
      · intro l
        have q := (e (G.symm l)).1
        rw [degree_at_insert G hx,if_neg (G.loop _)] at v
        omega
      · exact h i m v

end A404254Lean.Graph
