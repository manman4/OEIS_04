import A404254Lean.Term25.Block

/-! A large common non-neighbourhood forces a vertex of degree at most nine. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s D E P Q : Vertices} {x y : ℕ}

namespace Block
variable (r : Block G s E D)
include r

theorem misses_single (a : x ∈ s \ (E ∪ D)) (b : x ∉ lost G s E D) :
    ∃ P ∈ parts G D, P.card = 1 ∧ Disjoint P (G.nbr D x) := by
  have l := (r.thin.shape (free_sub r.region r.bad.free) r.large).1
  obtain ⟨P,p,d⟩ := r.thin.missing (G.nbr_subset D x)
    (r.bad.row_free (mem_sdiff.mp a).1 r.region) l.ge
  obtain ⟨_,_,u,v,_⟩ := r.thin.data p
  exact ⟨P,p,by
    by_contra h
    exact b (mem_filter.mpr ⟨a,P,p,by omega,d⟩),d⟩

theorem unique_single (p : P ∈ parts G D) (k : P.card = 1) :
    D.card = 7 ∧ ∀ Q ∈ parts G D, Q.card = 1 → Q = P := by
  obtain ⟨c,e,_⟩ := r.thin.shape (free_sub r.region r.bad.free) r.large
  let U := (parts G D).filter fun R => R.card = 2
  have rem : ((parts G D) \ U).card ≤ 1 := by
    rw [card_sdiff_of_subset (show U ⊆ parts G D from filter_subset ..),c]
    have := r.large
    change D.card = 4 + U.card at e
    omega
  have miss {R} (t : R ∈ parts G D) (m : R.card = 1) : R ∈ parts G D \ U :=
    mem_sdiff.mpr ⟨t,fun i => by have := (mem_filter.mp i).2; omega⟩
  have pos := card_pos.mpr (show (parts G D \ U).Nonempty from ⟨_,miss p k⟩)
  rw [card_sdiff_of_subset (show U ⊆ parts G D from filter_subset ..),c] at pos
  change D.card = 4 + U.card at e
  have := r.large
  exact ⟨by omega,fun _ q m => card_le_one.mp rem _ (miss q m) _ (miss p k)⟩

theorem seven (n : s.card = 25) :
    D.card = 7 ∧ ∃ z ∈ D, (G.nbr s z).card ≤ 9 := by
  have ub := (r.thin.shape (free_sub r.region r.bad.free) r.large).2.2
  have sm := r.small
  have size : (s \ (E ∪ D)).card > 3 := by
    rw [card_sdiff_of_subset (union_subset r.ends r.region),card_union_of_disjoint r.sep,
      r.two,n]
    omega
  obtain ⟨x,a,b⟩ := not_subset.mp (show ¬s \ (E ∪ D) ⊆ lost G s E D from
    fun k => (not_le.mpr size) ((card_le_card k).trans sm))
  obtain ⟨P,p,k,_⟩ := r.misses_single a b
  obtain ⟨c,unique⟩ := r.unique_single p k
  obtain ⟨z,m⟩ := card_pos.mp (show 0 < P.card by omega)
  have zd := (r.thin.data p).1 m
  refine ⟨c,z,zd,?_⟩
  have sub : G.nbr s z ⊆ D.erase z ∪ lost G s E D := by
    intro y hy
    obtain ⟨u,e⟩ := mem_filter.mp hy
    by_cases d : y ∈ D
    · exact mem_union_left _ (mem_erase.mpr ⟨(Graph.ne e).symm,d⟩)
    have t : y ∉ E := fun i => r.join P p (mem_union_right _ m) (mem_union_left _ i) e
    have o : y ∈ s \ (E ∪ D) := mem_sdiff.mpr ⟨u,fun j => (mem_union.mp j).elim t d⟩
    apply mem_union_right
    by_contra h
    obtain ⟨Q,q,w,j⟩ := r.misses_single o h
    rw [unique Q q w] at j
    exact disjoint_left.mp j m (mem_filter.mpr ⟨zd,G.symm e⟩)
  have l := (card_le_card sub).trans (card_union_le ..)
  rw [card_erase_of_mem zd,c] at l
  omega
end Block

theorem make_block (b : Bad G s) (a : SeesTwo G s) (m : x ∈ s) (p : y ∈ G.miss s x)
    (e : D = G.miss s x ∩ G.miss s y) (k : 7 ≤ D.card) : Block G s {x,y} D := by
  obtain ⟨u,t,w⟩ := mem_filter.mp p
  subst D
  have h : Thin G (G.miss s x ∩ G.miss s y) :=
    fun _ i => a.matching m u t.symm w i
  refine ⟨b,a,insert_subset m (singleton_subset_iff.mpr u),by simp [Ne.symm t],
    Subset.trans inter_subset_left (G.miss_subset s x),disjoint_left.mpr ?_,h,k,?_⟩
  · intro i hi j
    obtain ⟨l,r⟩ := mem_inter.mp j
    exact (mem_insert.mp hi).elim (mem_filter.mp l).2.1
      (fun g => (mem_filter.mp r).2.1 (mem_singleton.mp g))
  intro P pp
  obtain ⟨v,i,_⟩ := h.data pp
  rw [insert_union,singleton_union]
  apply indep_insert (miss_indep_extend (Subset.trans v inter_subset_right) i)
  intro z hz
  rcases mem_insert.mp hz with rfl|z'
  · exact w
  exact (mem_filter.mp (mem_inter.mp (v z')).1).2.2

theorem common_bound (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (m : x ∈ s) (p : y ∈ G.miss s x) :
    (G.miss s x ∩ G.miss s y).card ≤ 7 ∧
    ((∀ z ∈ s, 12 ≤ (G.nbr s z).card) → (G.miss s x ∩ G.miss s y).card ≤ 6) := by
  by_cases k : 7 ≤ (G.miss s x ∩ G.miss s y).card
  · obtain ⟨h,z,i,l⟩ := (make_block b a m p rfl k).seven n
    exact ⟨h.le,fun d => by have := d z (mem_filter.mp (mem_inter.mp i).1).1; omega⟩
  omega

end A404254Lean.Term25
