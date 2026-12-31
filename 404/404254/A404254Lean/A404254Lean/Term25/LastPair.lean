import A404254Lean.Term25.HighCases

/-! A triangle-free eight-set containing the new outside vertex.
Numbers on the outside vertices give their insertion order. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s H M Q : Vertices} {v x y : ℕ}

theorem previous_outside (u : 2 ≤ (Q ∩ M).card) (m : x ∈ Q ∩ M) :
    ∃! y, y ∈ (Q ∩ M).erase x ∧ ∀ z ∈ (Q ∩ M).erase x, z ≤ y := by
  have n : ((Q ∩ M).erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem m]; omega)
  obtain ⟨y,t,h⟩ := exists_max_image _ id n
  exact ⟨y,⟨t,h⟩,fun z j => le_antisymm (h z j.1) (j.2 y t)⟩

theorem last_pair_cut (n : Q.card = 8) (f : ¬G.tri Q)
    (h : x ∈ Q ∩ M) (j : y ∈ (Q ∩ M).erase x)
    (l : ∀ z ∈ (Q ∩ M).erase x, z ≤ y) :
    let R := (Q.erase x).erase y
    R.card = 6 ∧ ¬G.tri R ∧ (∀ z ∈ R ∩ M, z < y) ∧
      (G.adj x y → ∀ z ∈ R, ¬(G.adj x z ∧ G.adj y z)) ∧ insert x (insert y R) = Q := by
  have a := (mem_inter.mp h).1
  have b := (mem_inter.mp (mem_erase.mp j).2).1
  have t : y ∈ Q.erase x := mem_erase.mpr ⟨(mem_erase.mp j).1,b⟩
  have p : (Q.erase x).erase y ⊆ Q := Subset.trans (erase_subset ..) (erase_subset ..)
  refine ⟨by rw [card_erase_of_mem t,card_erase_of_mem a,n],
    fun e => f (tri_mono p e),?_,?_,by rw [insert_erase t,insert_erase a]⟩
  · intro z r
    obtain ⟨g,w⟩ := mem_inter.mp r
    exact lt_of_le_of_ne (l z (mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp g).2).1,
      mem_inter.mpr ⟨p g,w⟩⟩)) (mem_erase.mp g).1
  exact fun e z r q => f ⟨x,a,y,b,z,p r,e,q.1,q.2⟩

theorem one_outside (a : G.alphaLE (G.nbr s v) 3) (m : x ∈ Q)
    (k : Q.card = 8) (t : Q.erase x ⊆ insert v (G.nbr s v))
    (hit : ∀ U ⊆ G.nbr s v, U.card = 7 → ¬G.tri U → G.hasEdge (G.nbr U x)) :
    G.tri Q := by
  have sz : (Q.erase x).card = 7 := by rw [card_erase_of_mem m,k]
  by_contra f
  by_cases e : v ∈ Q.erase x
  · have u : (Q.erase x).erase v ⊆ G.nbr s v := by
      intro y r
      exact (mem_insert.mp (t (mem_erase.mp r).2)).resolve_left (mem_erase.mp r).1
    have sub : (Q.erase x).erase v ⊆ G.nbr Q v := fun _ r =>
      mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp r).2).2,(mem_filter.mp (u r)).2⟩
    have c := a _ u (indep_sub sub (indep_nbr f (mem_erase.mp e).2))
    rw [card_erase_of_mem e,sz] at c
    omega
  have sub : Q.erase x ⊆ G.nbr s v := fun y r =>
    (mem_insert.mp (t r)).resolve_left (fun g => e (g ▸ r))
  have h := hit _ sub sz (fun j => f (tri_mono (erase_subset ..) j))
  exact f (by simpa [insert_erase m] using
    (tri_insert_iff.mpr (.inr h) : G.tri (insert x (Q.erase x))))

theorem later_cliques : G.alphaLE s 2 ↔
    ∀ x ∈ s, G.clique ((G.miss s x).filter fun y => x < y) := by
  constructor
  · intro a x m y l z r d
    have e := miss_alpha a m
    by_contra f
    have := e _ (insert_subset (mem_filter.mp l).1 (singleton_subset_iff.mpr
      (mem_filter.mp r).1)) (indep_pair f)
    simp [d] at this
  intro h
  apply alpha_iff.mpr
  rintro ⟨I,u,n,i⟩
  obtain ⟨x,j,l⟩ := exists_min_image I id (card_pos.mp (by omega))
  have t : I.erase x ⊆ ((G.miss s x).filter fun y => x < y) := by
    intro y m
    obtain ⟨d,r⟩ := mem_erase.mp m
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨u r,d,i j r⟩,lt_of_le_of_ne (l y r) d.symm⟩
  have c : (I.erase x).card ≤ 1 := card_le_one.mpr fun _ p _ q =>
    Classical.byContradiction fun d => i (mem_erase.mp p).2 (mem_erase.mp q).2 (h x (u j) (t p) (t q) d)
  rw [card_erase_of_mem j,n] at c
  omega

end A404254Lean.Term25
