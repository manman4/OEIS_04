import A404254Lean.Fourteen

/-! A triangle-free 2-regular graph of order at most seven cannot split into
two components. This applies both to order five and to the complement at seven. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {T G : Graph} {s u : Vertices} {a b c : ℕ}

structure SmallRegular (T : Graph) (s : Vertices) : Prop where
  size : s.card ≤ 7
  reg : ∀ x ∈ s, (T.nbr s x).card = 2
  thin : ¬T.tri s

theorem seven_complement (f : G.free s 4) (h : G.hits s 5) (n : s.card = 7) :
    G.compl.SmallRegular s := by
  refine ⟨n.le,?_,?_⟩
  · intro x hx
    have d := p5_regular f h n.ge hx
    have m := G.card_nbr_add_miss hx
    have e : G.compl.nbr s x = G.miss s x := by ext i; simp [nbr,compl,miss,ne_comm]
    rw [e]
    omega
  · intro t
    obtain ⟨u,hu,cu,c⟩ := triangle_clique t
    obtain ⟨x,hx,y,hy,xy,e⟩ := exists_nonedge (free_sub (sdiff_subset (s:=s) (t:=u)) f)
      (by rw [card_sdiff_of_subset hu,n,cu])
    have b : ({x,y} : Vertices) ⊆ s \ u := by simp [insert_subset_iff,hx,hy]
    have d := union_bound (Subset.trans b sdiff_subset) hu
      (disjoint_of_subset_left b sdiff_disjoint) (indep_pair e) (clique_compl_iff.mp c)
    simp [xy,cu] at d
    have := hits_iff.mp h
    omega

namespace SmallRegular
variable (g : T.SmallRegular s)
include g

theorem pair_exact (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (ab : T.adj a b)
    (ac : T.adj a c) (bc : b ≠ c) : T.nbr s a = {b,c} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_filter.mpr ⟨hb,ab⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hc,ac⟩))
  · simp [g.reg a ha,bc]

theorem other_neighbor (ha : a ∈ s) (b : ℕ) : ∃ c ∈ s, T.adj a c ∧ c ≠ b := by
  obtain ⟨x,y,d,e⟩ := card_eq_two.mp (g.reg a ha)
  have m : x ∈ T.nbr s a := by simp [e]
  have l : y ∈ T.nbr s a := by simp [e]
  by_cases p : x = b
  · exact ⟨y,(mem_filter.mp l).1,(mem_filter.mp l).2,by omega⟩
  · exact ⟨x,(mem_filter.mp m).1,(mem_filter.mp m).2,p⟩

theorem closed_min (sub : u ⊆ s) (p : u.Nonempty)
    (closed : ∀ x ∈ u, T.nbr s x ⊆ u) : 4 ≤ u.card := by
  obtain ⟨x,m⟩ := p
  obtain ⟨b,c,d,e⟩ := card_eq_two.mp (g.reg x (sub m))
  have y : b ∈ T.nbr s x := by simp [e]
  have z : c ∈ T.nbr s x := by simp [e]
  obtain ⟨v,hv,bv,vx⟩ := g.other_neighbor (mem_filter.mp y).1 x
  have q : v ≠ c := fun h => indep_nbr g.thin (sub m) y (h.symm ▸ z) bv
  have vc : v ∉ ({x,b,c} : Vertices) := by simp [vx,q,(ne bv).symm]
  have k : insert v ({x,b,c} : Vertices) ⊆ u :=
    insert_subset (closed _ (closed _ m y) (mem_filter.mpr ⟨hv,bv⟩))
      (insert_subset m (insert_subset (closed _ m y) (singleton_subset_iff.mpr (closed _ m z))))
  have h := card_le_card k
  rwa [card_insert_of_notMem vc,triple_card (ne (mem_filter.mp y).2) (ne (mem_filter.mp z).2) d] at h

theorem all_closed (sub : u ⊆ s) (p : u.Nonempty)
    (closed : ∀ x ∈ u, T.nbr s x ⊆ u) : u = s := by
  apply eq_of_subset_of_card_le sub
  by_contra! r
  have l := g.closed_min sub p closed
  have e : (s \ u).card = s.card - u.card := card_sdiff_of_subset sub
  have n := g.size
  suffices 4 ≤ (s \ u).card by omega
  apply g.closed_min sdiff_subset (card_pos.mp (by omega))
  intro x m y t
  obtain ⟨xs,xu⟩ := mem_sdiff.mp m
  obtain ⟨ys,xy⟩ := mem_filter.mp t
  exact mem_sdiff.mpr ⟨ys,fun yu => xu (closed y yu (mem_filter.mpr ⟨xs,T.symm xy⟩))⟩

end SmallRegular
end A404254Lean.Graph
