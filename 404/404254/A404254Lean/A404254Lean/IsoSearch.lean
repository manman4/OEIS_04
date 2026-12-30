import A404254Lean.Keys

/-! The isomorphism test fixes the next source and branches over unused targets.
A partial map outside the assigned set is immaterial. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G H J : Graph} {s t u w : Vertices} {f g : ℕ → ℕ}

def iso (G H : Graph) (s t : Vertices) : Prop :=
  ∃ f, Relabel G H s f ∧ s.image f = t

theorem iso_self (G : Graph) (s : Vertices) : iso G G s s :=
  ⟨id,⟨fun _ _ _ _ e => e,fun _ _ _ _ => Iff.rfl⟩,image_id⟩

theorem iso_trans (a : iso G H s t) (b : iso H J t w) : iso G J s w := by
  obtain ⟨f,r,rfl⟩ := a
  obtain ⟨g,q,rfl⟩ := b
  refine ⟨g ∘ f,⟨?_,?_⟩,image_image.symm⟩
  · exact fun _ hi _ hj e => r.inj hi hj (q.inj (mem_image_of_mem _ hi) (mem_image_of_mem _ hj) e)
  · exact fun _ hi _ hj => (q.edge _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj)).trans
      (r.edge _ hi _ hj)

theorem iso_symm (a : iso G H s t) : iso H G t s := by
  obtain ⟨f,r,rfl⟩ := a
  have h : ∀ j, ∃ i, j ∈ s.image f → i ∈ s ∧ f i = j := by
    intro j
    by_cases m : j ∈ s.image f
    · obtain ⟨i,hi,e⟩ := mem_image.mp m
      exact ⟨i,fun _ => ⟨hi,e⟩⟩
    · exact ⟨0,fun h => absurd h m⟩
  choose g hg using h
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro i hi j hj e
    exact (hg i hi).2.symm.trans ((congrArg f e).trans (hg j hj).2)
  · intro i hi j hj
    have e := r.edge _ (hg i hi).1 _ (hg j hj).1
    rw [(hg i hi).2,(hg j hj).2] at e
    exact e.symm
  · ext i
    constructor
    · intro m
      obtain ⟨j,hj,rfl⟩ := mem_image.mp m
      exact (hg _ hj).1
    · intro hi
      have m := mem_image_of_mem f hi
      exact mem_image.mpr ⟨f i,m,r.inj (hg _ m).1 hi (hg _ m).2⟩

def matchStep (G H : Graph) (s t u : Vertices) (f : ℕ → ℕ) (v : ℕ) (g : ℕ → ℕ) : Prop :=
  (∀ i ∈ u, g i = f i) ∧ g v ∈ t \ u.image f ∧
  G.label s v = H.label t (g v) ∧ ∀ i ∈ u, H.adj (g v) (f i) ↔ G.adj v i

def matchSearch (G H : Graph) (s t : Vertices) : ℕ → Vertices → (ℕ → ℕ) → Prop
  | 0,u,f => u = s ∧ u.image f = t
  | k+1,u,f => ∃ g, ∃ v ∈ s \ u, (∀ i ∈ s \ u, v ≤ i) ∧
      matchStep G H s t u f v g ∧ matchSearch G H s t k (insert v u) g

theorem match_preserves {v : ℕ} (r : Relabel G H u f) (a : matchStep G H s t u f v g) :
    Relabel G H (insert v u) g := by
  have d : ∀ i ∈ u, g v ≠ f i := fun i hi e =>
    (mem_sdiff.mp a.2.1).2 (mem_image.mpr ⟨i,hi,e.symm⟩)
  constructor
  · intro i hi j hj
    change i ∈ insert v u at hi
    change j ∈ insert v u at hj
    rcases mem_insert.mp hi with rfl|x <;> rcases mem_insert.mp hj with rfl|y
    · exact fun _ => rfl
    · rw [a.1 j y]
      exact fun e => absurd e (d j y)
    · rw [a.1 i x]
      exact fun e => absurd e.symm (d i x)
    · rw [a.1 i x,a.1 j y]
      exact fun e => r.inj x y e
  · intro i hi j hj
    rcases mem_insert.mp hi with rfl|x <;> rcases mem_insert.mp hj with rfl|y
    · simp [Graph.loop]
    · rw [a.1 j y]
      exact a.2.2.2 j y
    · rw [a.1 i x,flip,flip (G:=G)]
      exact a.2.2.2 i x
    · rw [a.1 i x,a.1 j y]
      exact r.edge i x j y

theorem match_sound {k : ℕ} (r : Relabel G H u f) (a : matchSearch G H s t k u f) :
    iso G H s t := by
  induction k generalizing u f with
  | zero =>
    rw [matchSearch] at a
    exact ⟨f,a.1 ▸ r,a.1 ▸ a.2⟩
  | succ k ih =>
    rw [matchSearch] at a
    obtain ⟨g,v,_,_,b,c⟩ := a
    exact ih (match_preserves r b) c

theorem mask_decreases {v : ℕ} (hv : v ∈ s \ u) :
    (s \ insert v u).card + 1 = (s \ u).card := by
  have e : s \ insert v u = (s \ u).erase v := by
    ext i
    simp only [mem_erase,mem_sdiff,mem_insert]
    tauto
  rw [e,card_erase_add_one hv]

theorem match_complete {k : ℕ} (r : Relabel G H s f) (h : s.image f = t) (b : u ⊆ s)
    (e : (s \ u).card = k) : matchSearch G H s t k u f := by
  induction k generalizing u with
  | zero =>
    have a := Subset.antisymm b (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp e))
    rw [matchSearch,a]
    exact ⟨rfl,h⟩
  | succ k ih =>
    have m : (s \ u).Nonempty := card_pos.mp (by omega)
    obtain ⟨v,hv,l⟩ := exists_min_image (s \ u) id m
    obtain ⟨x,y⟩ := mem_sdiff.mp hv
    rw [matchSearch]
    refine ⟨f,v,hv,l,⟨fun _ _ => rfl,?_,?_,fun _ hi => r.edge _ x _ (b hi)⟩,
      ih (insert_subset x b) (by have := mask_decreases hv; omega)⟩
    · rw [← h]
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ x,?_⟩
      intro a
      obtain ⟨i,hi,eq⟩ := mem_image.mp a
      exact y (r.inj (b hi) x eq ▸ hi)
    · rw [← h]
      exact (r.same_label x).symm

theorem matchSearch_iff : (∃ f, matchSearch G H s t s.card ∅ f) ↔ iso G H s t := by
  constructor
  · rintro ⟨f,h⟩
    exact match_sound ⟨fun _ h => by simp at h,fun _ h => by simp at h⟩ h
  · rintro ⟨f,r,e⟩
    exact ⟨f,match_complete r e (empty_subset _) (by simp)⟩

end A404254Lean.Graph
