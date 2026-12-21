import A401266Lean.RouteOrder

/-! A route candidate covers the five points outside X and has exactly two internal edges. The path and cycle tests refer to this restricted core, not to the full system on the other side. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace SevenRoutes
variable {R : Points} {E : Family} {k : ℕ}
variable {M N G : Family} {e : ℕ → ℕ}
open RowSearch

structure Candidate (T X : Points) (G M : Family) : Prop where
  pairs : PairsOn T M
  free : M ⊆ unused G T
  meet : ∀ p ∈ M, (p ∩ X).Nonempty
  cover : T \ X ⊆ M.biUnion id
  count : (M.filter fun p => p ⊆ X).card = 2
  hits : Hits (targets T G 8) M

def Test (T X : Points) (G : Family) (R : Points) (E : Family) (r : ℕ → Family) : Prop :=
  (∀ i ∈ R, Candidate T X G (r i)) ∧
  (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (r i) (r j)) ∧
  ∀ i j, ({i,j} : Points) ∈ E → Hits (targets T G 7) (r i ∪ r j)

theorem Route.test (g : Route Y (restrict H Y) D R E k) (s : Sides V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) (ha : alpha V H ≤ 8) :
    let T := coreSet a b X D
    Test T X (restrict H T) R E (row H T) := by
  refine ⟨?_,fun _ hi _ _ ne => g.separate s h hi ne,fun _ _ edge => (g.adjacent s h ha edge).2⟩
  intro i hi
  obtain ⟨_,num,fe⟩ := g.split s h hv hi ha
  have o : Oriented V H a b c d Y X := Or.inr s
  have out : i ∈ V \ coreSet a b X D := by rw [o.outside]; exact (g.2.2.1 i hi).1
  refine ⟨h.row_pairs (mem_sdiff.mp out).2,fe.1,fun _ hp => g.meet s h hi hp,?_,num,fe.2.2⟩
  intro z hz
  by_contra miss
  exact (mem_sdiff.mp hz).2 (g.omitted_sub s h hv hi (mem_sdiff.mpr ⟨sdiff_subset hz,miss⟩))

theorem hits_map (inj : Function.Injective e) (hit : Hits (targets T G k) M) :
    Hits (targets (T.image e) (rename e G) k) (rename e M) := by
  intro I hi
  obtain ⟨si,fi,ci⟩ := mem_targets.mp hi
  obtain ⟨J,sj,rfl⟩ := subset_image_iff.mp si
  rw [card_image_of_injective _ inj] at ci
  obtain ⟨p,hp,sp⟩ := hit J (mem_targets.mpr ⟨sj,(free_rename inj).mp fi,ci⟩)
  exact ⟨p.image e,mem_image_of_mem _ hp,image_mono _ sp⟩

theorem Candidate.map (m : Candidate T X G M) (inj : Function.Injective e) :
    Candidate (T.image e) (X.image e) (rename e G) (rename e M) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,hits_map inj m.hits⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact image_mono _ (m.pairs.sub q hq)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (card_image_of_injective _ inj).trans (m.pairs.size q hq)
  · intro p hp q hq ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    exact (disjoint_image inj).mpr (m.pairs.sep hu hv (fun eq => ne (eq ▸ rfl)))
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨image_mono _ (m.pairs.sub _ hq),
      (card_image_of_injective _ inj).trans (m.pairs.size _ hq)⟩,?_⟩
    intro t ht sub
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp (m.free hq)).2 _ hu ((image_subset_image_iff inj).mp sub)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    rw [← image_inter _ _ inj]
    exact (m.meet q hq).image _
  · rw [← image_sdiff _ _ inj]
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨p,hp,mem⟩ := mem_biUnion.mp (m.cover hu)
    exact mem_biUnion.mpr ⟨p.image e,mem_image_of_mem _ hp,mem_image_of_mem _ mem⟩
  · unfold rename
    rw [filter_image,card_image_of_injective _ (image_injective inj)]
    simp only [image_subset_image_iff inj,m.count]

theorem Test.map {r : ℕ → Family} (t : Test T X G R E r) (inj : Function.Injective e) :
    Test (T.image e) (X.image e) (rename e G) R E (fun i => rename e (r i)) := by
  refine ⟨fun _ hi => (t.1 _ hi).map inj,?_,?_⟩
  · intro i hi j hj ne
    exact (disjoint_image (image_injective inj)).mpr (t.2.1 i hi j hj ne)
  · intro i j edge
    have m := hits_map inj (t.2.2 i j edge)
    simp only [rename,image_union] at m
    exact m

end SevenRoutes

end A401266Lean
