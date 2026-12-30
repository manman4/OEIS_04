import A404254Lean.Pentagon
import A404254Lean.Thirteen

/-! The last case of the lower bound at ten can also be handled locally.
For degree two the two neighbourhoods overlap, leaving at least five
points outside the first two layers. -/
namespace A404254Lean
open Finset Graph
open scoped Classical

namespace Graph
variable {G T : Graph} {s u w : Vertices} {v : ℕ}

theorem far_extend (i : T.indep (T.nbr s v)) (a : T.alphaLE s 4)
    (h : u ⊆ s \ (T.nbr s v ∪ T.twoSteps s v)) (j : T.indep u) :
    (T.nbr s v).card + u.card ≤ 4 := by
  have d : Disjoint (T.nbr s v) u := by
    apply disjoint_left.mpr
    intro x hx hu
    exact (mem_sdiff.mp (h hu)).2 (mem_union_left _ hx)
  rw [← card_union_of_disjoint d]
  apply a _ (union_subset (nbr_subset ..) (Subset.trans h sdiff_subset))
  have cross {x y} (hx : x ∈ T.nbr s v) (hy : y ∈ u) (e : T.adj x y) : False := by
    obtain ⟨sy,r⟩ := mem_sdiff.mp (h hy)
    exact r (mem_union_right _ (mem_filter.mpr ⟨sy,x,hx,e⟩))
  intro x hx y hy e
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact i hx hy e
  · exact cross hx hy e
  · exact cross hy hx (T.symm e)
  · exact j hx hy e

theorem ten_low_degree (hs : 10 ≤ s.card) (t : ¬G.compl.tri s)
    (h : G.hits s 5) (a : G.compl.alphaLE s 4) (hv : v ∈ s) :
    (G.compl.nbr s v).card ≤ 2 := by
  let T := G.compl
  let W := s \ (T.nbr s v ∪ T.twoSteps s v)
  have i := indep_nbr t hv
  have b := a _ (show T.twoSteps s v ⊆ s from filter_subset ..) (independent_twoSteps t h hv)
  have d := a _ (nbr_subset ..) i
  have bd := card_union_le (T.nbr s v) (T.twoSteps s v)
  have cw : 6 ≤ W.card + (T.nbr s v).card := by
    have k := card_le_card (show s ⊆ W ∪ (T.nbr s v ∪ T.twoSteps s v) by
      exact fun x hx => by
        by_cases z : x ∈ T.nbr s v ∪ T.twoSteps s v
        · exact mem_union_right _ z
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,z⟩))
    have := card_union_le W (T.nbr s v ∪ T.twoSteps s v)
    omega
  change (T.nbr s v).card ≤ 2
  change (T.nbr s v).card ≤ 4 at d
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by omega)
  have z := far_extend i a (show ({x} : Vertices) ⊆ W from singleton_subset_iff.mpr hx)
    (indep_single T x)
  rw [card_singleton] at z
  change (T.nbr s v).card + 1 ≤ 4 at z
  obtain ⟨p,hp,q,hq,pq,e⟩ := exists_nonedge
    (free_sub (show W ⊆ s from sdiff_subset) (free_three_iff.mpr t)) (by omega)
  have z' := far_extend i a (show ({p,q} : Vertices) ⊆ W by simp [insert_subset_iff,hp,hq])
    (indep_pair e)
  simpa [pq] using z'

theorem degree_one_independent {k : ℕ} (d : ∀ i ∈ s, (T.nbr s i).card ≤ 1)
    (c : 2*k ≤ s.card) : ∃ u ⊆ s, u.card = k ∧ T.indep u := by
  induction k generalizing s with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp [indep]⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
    have z := d x hx
    have b := card_nbr_add_miss T hx
    have sub := T.miss_subset s x
    have d' : ∀ i ∈ T.miss s x, (T.nbr (T.miss s x) i).card ≤ 1 := by
      intro i hi
      exact (card_le_card (filter_subset_filter _ sub)).trans (d i (sub hi))
    obtain ⟨u,hu,cu,j⟩ := ih d' (by omega)
    exact ⟨insert x u,insert_subset_iff.mpr ⟨hx,Subset.trans hu sub⟩,
      by rw [card_insert_of_notMem (miss_excludes hu),cu],miss_indep_extend hu j⟩

theorem twoSteps_pair {p q : ℕ} (e : T.nbr s v = {p,q}) (d : ∀ i ∈ s, (T.nbr s i).card ≤ 2)
    (hv : v ∈ s) : (T.twoSteps s v).card ≤ 3 := by
  have hp : p ∈ T.nbr s v := by simp [e]
  have hq : q ∈ T.nbr s v := by simp [e]
  have sub : T.twoSteps s v ⊆ T.nbr s p ∪ T.nbr s q := by
    intro x hx
    obtain ⟨sx,w,hw,f⟩ := mem_filter.mp hx
    simp only [e,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨sx,f⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨sx,f⟩)
  have np := mem_filter.mp hp
  have nq := mem_filter.mp hq
  have l := d p np.1
  have r := d q nq.1
  have h : v ∈ T.nbr s p ∩ T.nbr s q := mem_inter.mpr
    ⟨mem_filter.mpr ⟨hv,T.symm np.2⟩,mem_filter.mpr ⟨hv,T.symm nq.2⟩⟩
  have := card_pos.mpr ⟨v,h⟩
  have := card_union_add_card_inter (T.nbr s p) (T.nbr s q)
  exact (card_le_card sub).trans (by omega)

end Graph

theorem lower_ten : 5 ≤ F 10 := by
  apply F_lower_iff.mpr
  intro G s hs hf h
  obtain ⟨t,a⟩ := ten_complement hs.ge hf h
  let T := G.compl
  have d : ∀ v ∈ s, (T.nbr s v).card ≤ 2 := fun _ hv => ten_low_degree hs.ge t h a hv
  by_cases l : ∀ v ∈ s, (T.nbr s v).card ≤ 1
  · obtain ⟨u,hu,cu,i⟩ := degree_one_independent (k:=5) l (by omega)
    have := a u hu i
    omega
  push Not at l
  obtain ⟨v,hv,b⟩ := l
  have cv : (T.nbr s v).card = 2 := by have := d v hv; omega
  obtain ⟨p,q,_,e⟩ := card_eq_two.mp cv
  have cd := twoSteps_pair e d hv
  let W := s \ (T.nbr s v ∪ T.twoSteps s v)
  have cw : 5 ≤ W.card := by
    have sb : T.nbr s v ∪ T.twoSteps s v ⊆ s := union_subset (nbr_subset ..) (filter_subset ..)
    have := card_union_le (T.nbr s v) (T.twoSteps s v)
    unfold W
    rw [card_sdiff_of_subset sb]
    omega
  obtain ⟨u,hu,cu⟩ := exists_subset_card_eq cw
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := h _ (Subset.trans hu sdiff_subset) cu
  have c : G.clique {x,y,z} := by
    intro i hi j hj n
    simp only [mem_insert,mem_singleton] at hi hj
    have := G.symm xy
    have := G.symm xz
    have := G.symm yz
    grind
  have i := indep_compl_iff.mpr c
  have bnd := far_extend (indep_nbr t hv) a
    (show ({x,y,z} : Vertices) ⊆ W by exact Subset.trans (by simp [insert_subset_iff,hx,hy,hz]) hu) i
  rw [triple_card (ne xy) (ne xz) (ne yz)] at bnd
  change (T.nbr s v).card + 3 ≤ 4 at bnd
  omega

theorem ten_to_thirteen {n : ℕ} (l : 10 ≤ n) (r : n ≤ 13) : F n = 5 :=
  squeeze lower_ten upper_thirteen l r

theorem first_thirteen :
    ((List.range 13).map fun i => F (i+1)) = [1,2,2,2,3,4,4,4,4,5,5,5,5] := by
  change ((List.range 9).map fun i => F (i+1)) ++ [F 10,F 11,F 12,F 13] = _
  rw [first_nine,ten_to_thirteen (n:=10) (by decide) (by decide),
    ten_to_thirteen (n:=11) (by decide) (by decide),
    ten_to_thirteen (n:=12) (by decide) (by decide),
    ten_to_thirteen (n:=13) (by decide) (by decide)]
  rfl

end A404254Lean
