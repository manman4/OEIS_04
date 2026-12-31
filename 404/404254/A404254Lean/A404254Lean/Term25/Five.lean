import A404254Lean.Term25.Cut

/-! Reduction of a failure of two-neighbour incidence to five masks on 13 points. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s I W D : Vertices} {x y : ℕ}

def SeesTwo (G : Graph) (s : Vertices) := ∀ I ⊆ s, I.card = 4 → G.indep I →
    ∀ x ∈ s, x ∉ I → 2 ≤ (G.nbr I x).card

structure Lone (G : Graph) (W : Vertices) (x y : ℕ) : Prop where
  left : x ∈ W
  right : y ∈ W
  edge : G.adj x y
  only : ∀ i ∈ W, ∀ j ∈ W, G.adj i j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)

theorem Bad.lone (b : Bad G s) (n : s.card = 25) (a : I ⊆ s) (c : I.card = 4)
    (i : G.indep I) (m : x ∈ s) (o : x ∉ I) (z : (G.nbr I x).card < 2) :
    ∃ y, Lone G (insert x I) x y := by
  have pos : (G.nbr I x).Nonempty := by
    by_contra k
    have d := b.alpha n _ (insert_subset m a)
      (indep_insert i (fun j h e => k ⟨j,mem_filter.mpr ⟨h,e⟩⟩))
    rw [card_insert_of_notMem o,c] at d
    omega
  obtain ⟨y,hy⟩ := pos
  obtain ⟨my,e⟩ := mem_filter.mp hy
  have uniq : ∀ j ∈ I, G.adj x j → j = y :=
    fun _ hj hj' => card_le_one.mp (by omega : (G.nbr I x).card ≤ 1)
      _ (mem_filter.mpr ⟨hj,hj'⟩) _ hy
  refine ⟨y,mem_insert_self ..,mem_insert_of_mem my,e,?_⟩
  intro j hj k hk jk
  rcases mem_insert.mp hj with rfl|a' <;> rcases mem_insert.mp hk with rfl|b'
  · exact (G.loop _ jk).elim
  · exact .inl ⟨rfl,uniq _ b' jk⟩
  · exact .inr ⟨uniq _ a' (G.symm jk),rfl⟩
  · exact (i a' b' jk).elim

theorem Lone.thin (l : Lone G W x y) : ¬G.tri W := by
  rintro ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩
  have := l.only i hi j hj ij
  have := l.only i hi k hk ik
  have := ne jk
  have := ne l.edge
  grind

theorem Lone.no_back (l : Lone G W x y) (d : Disjoint (G.nbr D x) (G.nbr D y))
    {p q : Vertices} (a : p ⊆ W) (c : q ⊆ D) : ¬strikes G q p := by
  rintro ⟨v,hv,i,hi,j,hj,e⟩
  obtain ⟨mi,vi⟩ := mem_filter.mp hi
  obtain ⟨mj,vj⟩ := mem_filter.mp hj
  rcases l.only i (a mi) j (a mj) e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact disjoint_left.mp d (mem_filter.mpr ⟨c hv,G.symm vi⟩) (mem_filter.mpr ⟨c hv,G.symm vj⟩)
  · exact disjoint_left.mp d (mem_filter.mpr ⟨c hv,G.symm vj⟩) (mem_filter.mpr ⟨c hv,G.symm vi⟩)

structure Five (G : Graph) (W D : Vertices) (x y : ℕ) : Prop where
  five : W.card = 5
  size : D.card = 13
  free : G.free D 5
  alpha : G.alphaLE D 2
  lone : Lone G W x y
  apart : Disjoint (G.nbr D x) (G.nbr D y)
  rows : ∀ i ∈ W, G.free (G.nbr D i) 4
  cover : ∀ p ⊆ W, ∀ q ⊆ D, 3 ≤ q.card → q.card ≤ 5 → p.card + q.card = 8 →
    ¬G.tri q → strikes G p q

theorem Bad.reduce_five (b : Bad G s) (n : s.card = 25) (a : W ⊆ s) (c : W.card = 5)
    (l : Lone G W x y) : ∃ D, D ⊆ s ∧ Five G W D x y := by
  let C := G.nbr s x ∩ G.nbr s y
  let D := (s \ W) \ C
  have cs : C ⊆ s := Subset.trans inter_subset_left (G.nbr_subset s x)
  have cc := b.small cs (b.pair_free (a l.left) (a l.right) (Subset.refl s) l.edge)
  have cd : 13 ≤ D.card := by
    have h := card_le_card (show s \ W ⊆ D ∪ C from by
      intro i hi
      by_cases k : i ∈ C
      · exact mem_union_right _ k
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,k⟩))
    have e := card_union_le D C
    rw [card_sdiff_of_subset a] at h
    omega
  have ds : D ⊆ s := Subset.trans sdiff_subset sdiff_subset
  have dj : Disjoint W D := disjoint_sdiff_self_left.symm.mono_right sdiff_subset
  have ap : Disjoint (G.nbr D x) (G.nbr D y) := by
    apply disjoint_left.mpr
    intro z hz kz
    obtain ⟨mz,xz⟩ := mem_filter.mp hz
    exact (mem_sdiff.mp mz).2 (mem_inter.mpr
      ⟨mem_filter.mpr ⟨ds mz,xz⟩,mem_filter.mpr ⟨ds mz,(mem_filter.mp kz).2⟩⟩)
  have hit (p) (hp : p ⊆ W) (q) (hq : q ⊆ D) (k : p.card + q.card = 8)
      (t : ¬G.tri q) : strikes G p q :=
    (b.cross (Subset.trans hp a) (Subset.trans hq ds) (dj.mono hp hq) k
      (fun e => l.thin (tri_mono hp e)) t).resolve_right (l.no_back ap hp hq)
  have na : ¬∃ u ⊆ D, u.card = 3 ∧ G.indep u := by
    rintro ⟨u,hu,cu,iu⟩
    exact no_strike iu (hit W (Subset.refl _) u hu (by omega)
      (fun ⟨_,i,_,j,_,_,e,_⟩ => iu i j e))
  have f := free_sub ds b.free
  have lt : D.card < 14 := lt_of_not_ge (fun h => na (ramsey_fourteen f h))
  exact ⟨D,ds,c,by omega,f,alpha_iff.mpr na,l,ap,fun _ h => b.row_free (a h) ds,
    fun p hp q hq _ _ => hit p hp q hq⟩

theorem Bad.five_of_failure (b : Bad G s) (n : s.card = 25) (e : ¬SeesTwo G s) :
    ∃ W D x y, D ⊆ s ∧ Five G W D x y := by
  unfold SeesTwo at e
  push Not at e
  obtain ⟨I,a,c,i,x,m,o,z⟩ := e
  obtain ⟨y,l⟩ := b.lone n a c i m o z
  obtain ⟨D,d⟩ := b.reduce_five n (insert_subset m a) (by rw [card_insert_of_notMem o,c]) l
  exact ⟨_,D,x,y,d⟩

end A404254Lean.Term25
