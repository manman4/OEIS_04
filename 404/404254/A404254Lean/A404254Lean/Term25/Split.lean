import A404254Lean.Term25.Fourteen
import A404254Lean.Term25.Residual

/-! Mixed triangle-free sets in a neighbourhood of order fourteen. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {H A B Q : Vertices} {v x y z : ℕ}

theorem Inside.cross_row (h : Inside G H) (a : G.alphaLE H 3) (n : H.card = 14)
    (m : v ∈ H) (p : x ∈ G.miss H v) :
    let U := G.nbr H v
    let W := G.miss H v
    (5 ≤ (G.nbr U x).card + (G.nbr W x).card ∧ (G.nbr U x).card + (G.nbr W x).card ≤ 7) ∧
    G.alphaLE (U \ G.nbr U x) 2 ∧ (U.card = 7 → G.hasEdge (G.nbr U x)) := by
  obtain ⟨u,_,e⟩ := mem_filter.mp p
  have out : x ∉ G.nbr H v := fun l => e (mem_filter.mp l).2
  have d := (h.sides a n u).2.2.1
  rw [degree_cut m G x,if_neg (show ¬G.adj x v from fun g => e (G.symm g)),Nat.add_zero] at d
  refine ⟨d,alpha_sub ?_ (miss_alpha a u),?_⟩
  · intro i mi
    obtain ⟨w,o⟩ := mem_sdiff.mp mi
    exact mem_filter.mpr ⟨(mem_filter.mp w).1,fun q => out (q ▸ w),fun j => o (mem_filter.mpr ⟨w,j⟩)⟩
  intro c
  have j := h.hit _ (insert_subset u (G.nbr_subset H v))
    (by rw [card_insert_of_notMem out,c])
  exact (tri_insert_iff.mp j).resolve_left (nbr_small m h.free h.hit).1

theorem common_edge (h : G.free H 4) (u : A ⊆ H) (m : x ∈ H) (p : y ∈ H)
    (e : G.adj x y) : G.indep (G.nbr A x ∩ G.nbr A y) := by
  have f := nbr_free (show y ∈ G.nbr H x from mem_filter.mpr ⟨p,e⟩) (nbr_free m h)
  rw [common_nbr] at f
  exact indep_no_edge.mpr (free_two_iff.mp (free_sub
    (inter_subset_inter (filter_subset_filter _ u) (filter_subset_filter _ u)) f))

theorem triangle_link (h : G.free H 4) (m : z ∈ H) : ¬G.tri (G.nbr H z) :=
  free_three_iff.mp (nbr_free m h)

noncomputable def pool (G : Graph) (A B : Vertices) :=
  A.filter fun z => ¬G.hasEdge (G.nbr B z)

theorem in_pool : z ∈ pool G A B ↔ z ∈ A ∧
    ∀ x ∈ B, ∀ y ∈ B, G.adj x y → z ∉ G.nbr A x ∩ G.nbr A y := by
  constructor
  · intro i
    obtain ⟨p,q⟩ := mem_filter.mp i
    refine ⟨p,?_⟩
    intro x m y n e t
    obtain ⟨l,r⟩ := mem_inter.mp t
    exact q ⟨x,mem_filter.mpr ⟨m,G.symm (mem_filter.mp l).2⟩,
      y,mem_filter.mpr ⟨n,G.symm (mem_filter.mp r).2⟩,e⟩
  rintro ⟨p,q⟩
  refine mem_filter.mpr ⟨p,?_⟩
  rintro ⟨x,m,y,n,e⟩
  obtain ⟨l,r⟩ := mem_filter.mp m
  obtain ⟨s,t⟩ := mem_filter.mp n
  exact q x l y s e (mem_inter.mpr ⟨mem_filter.mpr ⟨p,G.symm r⟩,mem_filter.mpr ⟨p,G.symm t⟩⟩)

theorem pool_iff (u : Q ⊆ A) : Q ⊆ pool G A B ↔ ¬strikes G Q B := by
  constructor
  · exact fun l ⟨_,m,e⟩ => (mem_filter.mp (l m)).2 e
  exact fun h i m => mem_filter.mpr ⟨u m,fun e => h ⟨i,m,e⟩⟩

theorem without_center (u : Q ⊆ A) (a : ¬G.tri A) (b : ¬G.tri B) :
    ¬G.tri (Q ∪ B) ↔ Q ⊆ pool G A B ∧ ¬strikes G B Q := by
  rw [mixed (fun t => a (tri_mono u t)) b,pool_iff u,not_or]

theorem with_center (u : Q ⊆ G.nbr H v) (t : B ⊆ G.miss H v)
    (a : ¬G.tri (G.nbr H v)) (b : ¬G.tri B) :
    ¬G.tri (insert v (Q ∪ B)) ↔ Q ⊆ pool G (G.nbr H v) B ∧ G.indep Q := by
  have j : G.nbr (Q ∪ B) v = Q := by
    ext i
    constructor
    · intro m
      obtain ⟨k,l⟩ := mem_filter.mp m
      exact (mem_union.mp k).resolve_right (fun e => (mem_filter.mp (t e)).2.2 l)
    exact fun m => mem_filter.mpr ⟨mem_union_left _ m,(mem_filter.mp (u m)).2⟩
  rw [tri_insert_iff,not_or,without_center u a b,j,← indep_no_edge]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,no_strike h.2⟩,h.2⟩⟩

theorem must_use_B (h : Inside G H) (a : G.alphaLE H 3) (m : v ∈ H)
    (t : Q ⊆ H) (c : Q.card = 8) (d : Disjoint Q (G.miss H v)) : G.tri Q := by
  have sub : Q.erase v ⊆ G.nbr H v := by
    intro i l
    obtain ⟨e,k⟩ := mem_erase.mp l
    exact mem_filter.mpr ⟨t k,Classical.byContradiction fun z =>
      disjoint_left.mp d k (mem_filter.mpr ⟨t k,e,z⟩)⟩
  by_cases e : v ∈ Q
  · by_contra f
    have i : G.indep (Q.erase v) := by
      intro x u y p z
      exact f ⟨v,e,x,(mem_erase.mp u).2,y,(mem_erase.mp p).2,
        (mem_filter.mp (sub u)).2,(mem_filter.mp (sub p)).2,z⟩
    have := a _ (Subset.trans (erase_subset ..) t) i
    rw [card_erase_of_mem e,c] at this
    omega
  rw [erase_eq_of_notMem e] at sub
  have := (card_le_card sub).trans (h.bound _ m)
  omega

end A404254Lean.Term25
