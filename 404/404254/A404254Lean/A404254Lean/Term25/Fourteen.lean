import A404254Lean.Term25.Family
import A404254Lean.Term25.Parity

/-! Restrictions on any fourteen vertices in one neighbourhood. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s H I R A B : Vertices} {x v : ℕ}

structure Inside (G : Graph) (H : Vertices) : Prop where
  free : G.free H 4
  hit : G.hits H 8

theorem Inside.bound (h : Inside G H) : Cap G H 7 :=
  fun _ m => Nat.le_of_lt_succ (nbr_small m h.free h.hit).2

theorem Inside.sub (h : Inside G H) (sub : R ⊆ H) : Inside G R :=
  ⟨free_sub sub h.free,hits_sub sub h.hit⟩

theorem Bad.slice (b : Bad G s) (m : v ∈ s) (u : H ⊆ G.nbr s v) :
    Inside G H ∧ (G.alphaLE H 3 ∨ ∃ I ⊆ H, I.card = 4 ∧ G.indep I) :=
  ⟨⟨(b.inside m u).1,hits_sub (Subset.trans u (G.nbr_subset s v)) b.hits⟩,
    by rw [alpha_iff]; exact or_iff_not_imp_left.mpr (fun z => not_not.mp z)⟩

theorem Inside.sides (h : Inside G H) (a : G.alphaLE H 3) (n : H.card = 14) (m : x ∈ H) :
    (¬G.tri (G.nbr H x) ∧ G.alphaLE (G.nbr H x) 3) ∧
    (¬G.compl.tri (G.miss H x) ∧ G.compl.alphaLE (G.miss H x) 3) ∧
    (5 ≤ (G.nbr H x).card ∧ (G.nbr H x).card ≤ 7) ∧
    6 ≤ (G.miss H x).card ∧ (G.miss H x).card ≤ 8 := by
  have d := h.bound x m
  have f := free_sub (G.miss_subset H x) h.free
  have l := miss_alpha a m
  have z : (G.miss H x).card < 9 :=
    lt_of_not_ge (fun w => alpha_iff.mp l (ramsey_nine f w))
  have := G.card_nbr_add_miss m
  exact ⟨⟨(nbr_small m h.free h.hit).1,alpha_sub (G.nbr_subset ..) a⟩,
    ⟨free_three_iff.mp (compl_free l),compl_alpha f⟩,by omega,by omega⟩

structure RFamily (G : Graph) (R : Vertices) : Prop where
  free : G.free R 4
  alpha : G.alphaLE R 3
  cap : Cap G R 7

theorem RFamily.sub (h : RFamily G R) (u : A ⊆ R) : RFamily G A :=
  ⟨free_sub u h.free,alpha_sub u h.alpha,fun i m =>
    (card_le_card (filter_subset_filter _ u)).trans (h.cap i (u m))⟩

theorem Inside.rest (h : Inside G H) (n : H.card = 14) (i : Four G H I) :
    (H \ I).card = 10 ∧ RFamily G (H \ I) ∧ G.hits (H \ I) 8 := by
  have u := h.sub (sdiff_subset (s:=H) (t:=I))
  refine ⟨by rw [card_sdiff_of_subset i.1,n,i.2.1],⟨u.free,alpha_iff.mpr ?_,u.bound⟩,u.hit⟩
  rintro ⟨J,t,c,j⟩
  have := union_bound (Subset.trans t sdiff_subset) i.1 (disjoint_of_subset_left t sdiff_disjoint)
    j i.2.2
  have := hits_iff.mp h.hit
  have := i.2.1
  omega

theorem Inside.rows (h : Inside G H) (i : Four G H I) (m : x ∈ I) :
    ¬G.tri (G.nbr (H \ I) x) ∧
      ∀ Q ⊆ H \ I, Q.card = 7 → ¬G.tri Q → G.hasEdge (G.nbr Q x) := by
  refine ⟨fun c => (nbr_small (i.1 m) h.free h.hit).1
    (tri_mono (filter_subset_filter _ sdiff_subset) c),?_⟩
  intro Q t k a
  have o : x ∉ Q := fun y => (mem_sdiff.mp (t y)).2 m
  exact (tri_insert_iff.mp (h.hit _ (insert_subset (i.1 m) (Subset.trans t sdiff_subset))
    (by rw [card_insert_of_notMem o,k]))).resolve_left a

theorem Inside.shared (h : Inside G H) (i : Four G H I) (j : A ⊆ I) (t : B ⊆ H \ I)
    (k : A.card + B.card = 8) (f : ¬G.tri B) : strikes G A B := by
  have a := indep_sub j i.2.2
  have d := (disjoint_of_subset_left t sdiff_disjoint).symm.mono_left j
  have l := h.hit _ (union_subset (Subset.trans j i.1) (Subset.trans t sdiff_subset))
    ((card_union_of_disjoint d).trans k)
  exact ((mixed (fun ⟨_,p,_,q,_,_,e,_⟩ => a p q e) f).mp l).resolve_right (no_strike a)

theorem SeesTwo.sub (a : SeesTwo G s) (t : H ⊆ s) : SeesTwo G H :=
  fun _ u c i _ m o => a _ (Subset.trans u t) c i _ (t m) o

theorem SeesTwo.covers (a : SeesTwo G H) (i : Four G H I) (j : A ⊆ I) (k : A.card = 3)
    (m : x ∈ H \ I) : ∃ z ∈ A, G.adj z x := by
  obtain ⟨z,p⟩ := a.three i.1 i.2.1 i.2.2 (mem_sdiff.mp m).1 (mem_sdiff.mp m).2 j k
  exact ⟨z,(mem_filter.mp p).1,G.symm (mem_filter.mp p).2⟩

def NoMask (G : Graph) (H : Vertices) :=
  ∀ U ⊆ H, U.card ≤ 7 → ¬G.tri U →
    (∀ Q ⊆ H, Q.card = 7 → ¬G.tri Q → G.hasEdge (Q ∩ U)) → False

theorem Bad.maximum (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (none : ∀ H ⊆ G.nbr s v, H.card = 14 → Inside G H → SeesTwo G H → NoMask G H) :
    (G.nbr s v).card ≤ 14 := by
  by_contra! l
  obtain ⟨H,t,c⟩ := exists_subset_card_eq (show 14 ≤ (G.nbr s v).card by omega)
  obtain ⟨x,u,o⟩ := not_subset.mp (show ¬G.nbr s v ⊆ H from fun e => by
    have := card_le_card e; omega)
  obtain ⟨f,g⟩ := (b.inside m (Subset.refl _)).2 x u
  have sub := Subset.trans t (G.nbr_subset s v)
  apply none H t c (b.slice m t).1 (a.sub sub) _ (G.nbr_subset H x)
    ((card_le_card (show G.nbr H x ⊆ G.nbr (G.nbr s v) x from filter_subset_filter _ t)).trans
      (Nat.le_of_lt_succ g)) (fun e => f (tri_mono (filter_subset_filter _ t) e))
  intro Q p k h
  rw [← G.nbr_inter p x]
  exact b.row7 (mem_filter.mp u).1 (Subset.trans p sub) (fun y => o (p y)) k h

end A404254Lean.Term25
