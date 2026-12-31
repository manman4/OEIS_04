import A404254Lean.Term25.FixedScan

/-! Finite search interfaces for the two preliminary degree-twelve cases.
The two graphs on the parts and the incidence masks are restrictions of G.
Only H and M are inspected. In particular no value of F occurs here. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s H M I J : Vertices} {v : ℕ}

def Reaches (G : Graph) (H M R : Vertices) :=
  ∀ key, ∃ xs : List ℕ, xs.length = R.card ∧ Walk key (Step G H M) 0 R xs

def DirectEmpty := ∀ (G : Graph) (H M : Vertices), Frame G H M → G.alphaLE M 2 →
  ∀ I ⊆ H, ∀ J ⊆ H, I.card = 3 → J.card = 3 → Disjoint I J →
    G.indep I → G.indep J → RowSet G M I (G.nbr M) → RowSet G M J (G.nbr M) →
    weight G M (I ∪ J) + 24 ≤ G.supply M M 13 →
    ¬Reaches G H M (H \ (I ∪ J))

structure AvoidStart (G : Graph) (H M I J : Vertices) : Prop where
  inside : I ⊆ H
  outside : J ⊆ M
  sizes : (J.card = 1 ∧ I.card = 3) ∨ (J.card = 2 ∧ I.card = 2)
  ind : G.indep I
  other : G.indep J
  gap : J ⊆ omitted (G.nbr M) I M
  touch : ∀ U ⊆ M, U.card = 3 → G.indep U → ¬Disjoint J U
  rows : RowSet G M I (G.nbr M)
  links : ∀ x ∈ H \ I, FixedRow G M I (G.nbr M) (G.nbr I) x ∧
    2 ≤ (G.nbr M x ∩ J).card + (G.nbr I x).card
  scanned : ∀ x ∈ H \ I, FixedScan G M I x
  flags : ∀ x ∈ H \ I, ∀ y ∈ H \ I, x ≠ y →
    (G.adj x y → CanJoin G (G.nbr M) (G.nbr I) x y) ∧
    (¬G.adj x y → CanSeparate G M I (G.nbr M) (G.nbr I) x y)
  participation : ∀ key, ∀ x ∈ H \ I, Participates G M I (H \ I) (G.nbr M) (G.nbr I) key x

def AvoidEmpty := ∀ (G : Graph) (H M : Vertices), Frame G H M → ¬G.alphaLE M 2 →
  ∀ I J, AvoidStart G H M I J → ¬Reaches G H M (H \ I)

theorem direct_excluded (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (d : Band G s) (test : DirectEmpty) (m : v ∈ lowSet G s) :
    ¬G.alphaLE (G.miss s v) 2 := by
  intro h
  have w := frame b a n d m
  have l := (mem_filter.mp m).1
  obtain ⟨_,_,I,u,J,p,k,t,i,j,r,_,_⟩ := cheapest w.inside w.size (G.miss s v)
  exact test _ _ _ w h I u J p k t r i j (real_set b a l u i) (real_set b a l p j)
    (six_cost b d m (union_subset u p) (by rw [card_union_of_disjoint r,k,t]))
    (w.scan sdiff_subset)

theorem avoid_excluded (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (d : Band G s) (test : AvoidEmpty) (m : v ∈ lowSet G s)
    (h : ¬G.alphaLE (G.miss s v) 2) (Q : Vertices) (q : Four G s Q) (o : v ∉ Q) :
    False := by
  obtain ⟨U,u,k,i⟩ := not_not.mp (mt alpha_iff.mpr h)
  have w := frame b a n d m
  obtain ⟨l,c⟩ := mem_filter.mp m
  have no := b.no_four_neighbors l u k i
  have ind := indep_sub (inter_subset_left (s₁:=Q) (s₂:=G.nbr s v)) q.2.2
  obtain ⟨rs,_,j,g,_⟩ := fixed_shape b a l c q
  refine test G _ _ w h (Q ∩ G.nbr s v) (Q ∩ G.miss s v) ?_ (w.scan sdiff_subset)
  refine ⟨inter_subset_right,inter_subset_right,b.split_four a l u k i q.1 q.2.1 q.2.2 o,
    ind,j,g,fun _ p t e => b.touch l p t e q.1 q.2.1 q.2.2 o,rs,
    fun _ r => fixed_links b a l q o r,fun _ r => scan_fixed b a l inter_subset_right r,?_,?_⟩
  · intro x e y r ne
    have sub := G.nbr_subset s v
    exact ⟨real_join b (Subset.trans inter_subset_right sub) (G.miss_subset ..)
      (sub (mem_sdiff.mp e).1) (sub (mem_sdiff.mp r).1),
      real_separate b a l no inter_subset_right ind e r ne⟩
  exact fun key _ r => participates b a l no c inter_subset_right ind key r

theorem unavoidable_of_tests (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (d : Band G s) (first : DirectEmpty) (second : AvoidEmpty) : Unavoidable G s :=
  only_branch (fun _ m => direct_excluded b a n d first m)
    (fun _ m => avoid_excluded b a n d second m)

end A404254Lean.Term25
