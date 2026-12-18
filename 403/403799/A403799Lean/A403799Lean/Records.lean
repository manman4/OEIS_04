import A403799Lean.MatrixSeeds

/-! A catalogue can be certified by the two matrix templates and by key
membership for extensions of stored parents. The checker need not compare
each extension to every representative up to arbitrary isomorphism. -/
namespace A403799
open Finset
open scoped Classical

/-- A key stores its pair type and only the other classes. -/
def Emitted (model : Bool → Grid) (H : Bundle) (key : Bool × Bundle) : Prop :=
  ∃ (B : Bundle) (p : Equiv.Perm Point), B ⊆ H ∧ B.card = 2 ∧
    relabelFamily p B = anchors5 (model key.1) ∧ relabelFamily p (H \ B) = key.2

lemma emitted_decode {model H key} (h : Emitted model H key) :
    ∃ p : Equiv.Perm Point, relabelFamily p H = anchors5 (model key.1) ∪ key.2 ∧
      (anchors5 (model key.1)).card = 2 ∧ Disjoint (anchors5 (model key.1)) key.2 := by
  obtain ⟨B,p,sub,sz,a,b⟩ := h
  refine ⟨p,?_,?_,?_⟩
  · rw [← a,← b,relabelFamily,relabelFamily,relabelFamily,← image_union,union_sdiff_of_subset sub]
  · rw [← a,(extend_relabel (p := p) (Subset.refl B) rfl).2,sz]
  · rw [← a,← b]
    apply disjoint_left.mpr
    intro s x y
    obtain ⟨u,hu,rfl⟩ := mem_image.mp x
    obtain ⟨v,hv,eq⟩ := mem_image.mp y
    have same : v = u := Function.LeftInverse.injective (fun t => relabel_undo p t) eq
    exact (mem_sdiff.mp hv).2 (same.symm ▸ hu)

theorem emitted_collision {model H G k} (left : Emitted model H k)
    (right : Emitted model G k) : KeyMatch H G := by
  obtain ⟨p,a,size,apart⟩ := emitted_decode left
  obtain ⟨q,b,_⟩ := emitted_decode right
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp size
  rw [eq] at apart a b
  refine ⟨p,q,x,y,k.2,ne,disjoint_left.mp apart (by simp),disjoint_left.mp apart (by simp),?_,?_⟩
  · simpa using a
  · simpa using b

/-- Branches built by find_edge_disjoint_pclasses: choose the least
unused point, then the other two points of its triple. -/
def NewClass (A : Bundle) (B : Blocks 15) :=
  B.card = 5 ∧ Peels (fun s v => v ∈ s) (fun s => s ∈ extraPool A)
    firstFree B (univ : Face)

lemma new_class {H A : Bundle} (h : PartialFamily H) (sub : A ⊆ H)
    {B} (hb : B ∈ H \ A) : NewClass A B := by
  obtain ⟨bh,ba⟩ := mem_sdiff.mp hb
  obtain ⟨size,cov,three⟩ := h.1 B bh
  obtain ⟨r,eq,sz⟩ := axis_labels B (h.1 B bh)
  refine ⟨size,peel_cover _ _ _ _ _ ?_ ?_ (fun _ _ _ _ => mem_univ _) ?_⟩
  · intro s hs
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,three s hs⟩,?_⟩
    intro t ht
    obtain ⟨C,hc,tc⟩ := mem_biUnion.mp ht
    exact h.2 bh (sub hc) (by rintro rfl; contradiction) s hs t tc
  · intro s hs
    exact card_pos.mp (by rw [three s hs]; decide)
  · intro v _
    refine ⟨line5 r (r v),⟨eq ▸ mem_image_of_mem (line5 r) (mem_univ (r v)),by simp [line5]⟩,?_⟩
    rintro s ⟨hs,hv⟩
    rw [← eq] at hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    rw [(mem_filter.mp hv).2]

def Added (A D : Bundle) :=
  Disjoint A D ∧
  ((A.card = 2 ∧ D.card = 1) ∨ (A.card = 3 ∧ 1 ≤ D.card ∧ D.card ≤ 3) ∨
   (A.card = 6 ∧ (extraPool A).card = 5 ∧ D = {extraPool A})) ∧
  (∀ B ∈ D, NewClass A B) ∧
  Set.Pairwise (↑D : Set (Blocks 15)) (fun B C => ∀ s ∈ B, ∀ t ∈ C, Compatible s t)

theorem added_projection {A H : Bundle} (h : PartialFamily H) (sub : A ⊆ H)
    (cnt : A.card = parentSize H.card) (lo : 3 ≤ H.card) (hi : H.card ≤ 7)
    (forced : ForcedLast A H) : Added A (H \ A) := by
  refine ⟨disjoint_left.mpr (fun _ ha hd => (mem_sdiff.mp hd).2 ha),?_,
    fun _ hb => new_class h sub hb,
    fun _ x _ y ne => h.2 (mem_sdiff.mp x).1 (mem_sdiff.mp y).1 ne⟩
  have sz := card_sdiff_of_subset sub
  unfold parentSize at cnt
  by_cases seven : H.card = 7
  · obtain ⟨five,eq⟩ := forced seven
    have six : A.card = 6 := by simp [cnt,seven]
    have out : extraPool A ∉ A := by
      intro ha
      rw [insert_eq_of_mem ha] at eq
      rw [eq] at seven
      omega
    exact .inr (.inr ⟨six,five,by rw [eq]; ext; simp; grind⟩)
  · simp only [if_neg seven] at cnt
    split at cnt <;> omega

structure SearchRecords (model : Bool → Grid) (reps : Finset Bundle) : Prop where
  matrix : MatrixCheck model
  seeds : ∀ t, anchors5 (model t) ∈ reps
  entries : ∀ A ∈ reps, ∀ D, Added A D →
    ∃ k, Emitted model (A ∪ D) k ∧ ∃ G ∈ reps, Emitted model G k

theorem records_catalogue {model reps} (r : SearchRecords model reps) : Catalogue reps := by
  constructor
  · intro F h sz _
    obtain ⟨p,t,eq⟩ := normalize_pair r.matrix h sz
    exact ⟨p,by rw [eq]; exact r.seeds t⟩
  · intro A ha H h sub cnt lo hi last
    obtain ⟨k,cand,G,hG,saved⟩ := r.entries _ ha _ (added_projection h sub cnt lo hi last)
    rw [union_sdiff_of_subset sub] at cand
    exact ⟨G,hG,emitted_collision cand saved⟩

end A403799
