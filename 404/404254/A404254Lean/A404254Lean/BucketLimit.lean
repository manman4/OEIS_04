import A404254Lean.LossRange

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

variable {V C R T : Vertices}

namespace FarPair
noncomputable def bucket (G : Graph) (C R P : Vertices) :=
  (R \ fullPart G C R).filter fun x => G.miss R x ∩ fullPart G C R = P

variable (h : G.FarPair V C R u v) (n : C.card = 3)
include h n

theorem bucketLimit {P : Vertices} (m : P ∈ (fullPart G C R).powersetCard 2) :
    (bucket G C R P).card ≤ 5 - (fullPart G C R).card := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp m
  obtain ⟨l,r,d,eq⟩ := card_eq_two.mp sz
  have ml := sub (show l ∈ P by rw [eq]; simp)
  have mr := sub (show r ∈ P by rw [eq]; simp)
  have sv : fullPart G C R ⊆ V := Subset.trans (filter_subset ..) h.restSubset
  have ind := h.fullInd n
  have bd := atMostThreeCommon h.size h.free h.hit l (sv ml) r (sv mr) d (ind ml mr)
  have s' : (fullPart G C R \ P) ∪ bucket G C R P ⊆ G.miss V l ∩ G.miss V r := by
    apply union_subset
    · intro w' mw
      obtain ⟨fw,o⟩ := mem_sdiff.mp mw
      rw [eq,mem_insert,mem_singleton,not_or] at o
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨sv fw,o.1,ind ml fw⟩,
        mem_filter.mpr ⟨sv fw,o.2,ind mr fw⟩⟩
    · intro w' mw
      obtain ⟨a',b'⟩ := mem_filter.mp mw
      have vw := h.restSubset (mem_sdiff.mp a').1
      have atEnd {j' : ℕ} (mj : j' ∈ P) : w' ∈ G.miss V j' := by
        rw [← b'] at mj
        obtain ⟨_,e,f⟩ := mem_filter.mp (mem_inter.mp mj).1
        exact mem_filter.mpr ⟨vw,e.symm,fun g => f (G.symm g)⟩
      exact mem_inter.mpr ⟨atEnd (by rw [eq]; simp),atEnd (by rw [eq]; simp)⟩
  have dis : Disjoint (fullPart G C R \ P) (bucket G C R P) :=
    disjoint_left.mpr fun _ a' b' => (mem_sdiff.mp (mem_filter.mp b').1).2 (mem_sdiff.mp a').1
  have k' := (card_le_card s').trans bd
  rw [card_union_of_disjoint dis,card_sdiff_of_subset sub,sz] at k'
  omega

omit h n in
theorem familyLimit {α : Type} (s : Finset α) (f : α → Vertices) (k' : ℕ)
    (b' : ∀ i ∈ s, (f i).card ≤ k') : (s.biUnion f).card ≤ s.card * k' := by
  apply card_biUnion_le.trans
  induction s using Finset.induction_on with
  | empty => simp
  | @insert l s ml ih =>
    have a' := ih (fun i mi => b' i (mem_insert_of_mem mi))
    have c := b' l (mem_insert_self ..)
    rw [sum_insert ml,card_insert_of_notMem ml,Nat.add_mul,one_mul]
    omega

theorem onceFloor :
    16 ≤ (onceSet G C R).card + (fullPart G C R).card +
      (fullPart G C R).card.choose 2 * (5 - (fullPart G C R).card) := by
  have sub : (R \ fullPart G C R) \ onceSet G C R ⊆
      ((fullPart G C R).powersetCard 2).biUnion (bucket G C R) := by
    intro l ml
    obtain ⟨r,o⟩ := mem_sdiff.mp ml
    have e := (h.lossRange n r).resolve_left (fun b' => o (mem_filter.mpr ⟨r,b'⟩))
    exact mem_biUnion.mpr ⟨G.miss R l ∩ fullPart G C R,
      mem_powersetCard.mpr ⟨inter_subset_right,e⟩,mem_filter.mpr ⟨r,rfl⟩⟩
  have a' := (card_le_card sub).trans (familyLimit _ _ _ (fun _ m => h.bucketLimit n m))
  rw [card_powersetCard,card_sdiff_of_subset (show onceSet G C R ⊆ R \ fullPart G C R
    from filter_subset ..),card_sdiff_of_subset (show fullPart G C R ⊆ R from filter_subset ..),
    h.restSixteen n] at a'
  omega

end FarPair

end A404254Lean.Graph
