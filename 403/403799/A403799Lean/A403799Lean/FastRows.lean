import A403799Lean.SearchPacking

/-! The two batch filters use five-sets computed from an uncoloured packing.
The exceptional rows have one distinguished star and zero or one five-set. -/
namespace A403799
open Finset
open scoped Classical

def withinFive (T : Blocks 15) (s : Face) := T.filter fun p => p ⊆ s

def availableFive (T X : Blocks 15) (s : Face) : Prop :=
  s.card = 5 ∧ ((withinFive T s).card = 2 ∨
    ((withinFive T s).card = 1 ∧ ∀ p ∈ withinFive T s, p ∈ X ∧ s \ p ∈ unusedEdges T))

noncomputable def partitions5 (T X : Blocks 15) :=
  (univ : Finset (Blocks 15)).filter fun S =>
    S.card = 3 ∧ S.biUnion id = univ ∧ ∀ s ∈ S, availableFive T X s

variable {f : Paint} {m : Mark} {i : Label}
lemma within_packed (f : Paint) (s : Face) :
    withinFive (packed (allCherries f)) s = packed (inside f s) := by
  ext t
  simp only [withinFive,packed,inside,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,a⟩
    exact ⟨p,⟨hp,a⟩,rfl⟩
  · rintro ⟨p,⟨hp,a⟩,rfl⟩
    exact ⟨⟨p,hp,rfl⟩,a⟩

lemma packed_inside_card (hf : Valid f) (s : Face) :
    (packed (inside f s)).card = (inside f s).card := by
  apply card_image_iff.mpr
  intro p hp q hq e
  have sub : inside f s ⊆ allCherries f := filter_subset _ _
  exact support_inj f (by decide) hf (sub hp) (sub hq) e

theorem active_subset (hf : Valid f) :
    active f ⊆ partitions5 (packed (allCherries f)) (packed (extras f)) := by
  intro S h
  obtain ⟨a,b,c⟩ := (mem_filter.mp h).2
  refine mem_filter.mpr ⟨mem_univ _,a,b,?_⟩
  intro s hs
  have eq := packed_inside_card hf s
  rw [availableFive,within_packed,eq,unused_projection]
  refine ⟨(c s hs).1,?_⟩
  rcases (c s hs).2 with h2|⟨h1,get⟩
  · exact Or.inl h2
  refine Or.inr ⟨h1,?_⟩
  intro t ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  exact ⟨mem_image_of_mem support (get p hp).1,(get p hp).2⟩

/-- A five-set supplies a base pair with one common centre, or an
arm triangle together with its complementary outside edge. -/
def ownsFive (T : Blocks 15) (a : RawRow) (s : Face) : Prop :=
  s.card = 5 ∧
   (((withinFive T s).card = 1 ∧ ∀ p ∈ withinFive T s, p ∈ a.arms ∧ s \ p ∈ a.singles) ∨
    ((withinFive T s).card = 2 ∧ ∃ v, withinFive T s = a.stars v))

lemma own_projection (hf : Valid f) (m : Mark) {s} (h : Own f i s) :
    ownsFive (packed (allCherries f)) (raw f m i) s := by
  have eq := packed_inside_card hf s
  rw [ownsFive,within_packed,eq]
  refine ⟨h.1,?_⟩
  rcases h.2.2 with ⟨one,w⟩|⟨two,v,w⟩
  · refine Or.inl ⟨one,?_⟩
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact ⟨mem_image_of_mem support (w p hp).1,mem_filter.mpr (w p hp).2⟩
  · exact Or.inr ⟨two,v,congrArg packed w⟩

def regular5 (T : Blocks 15) (a : RawRow) : Prop :=
  ∃ S : Blocks 15, S.card = 3 ∧ S.biUnion id = univ ∧ ∀ s ∈ S, ownsFive T a s

def tail5 (T : Blocks 15) (a : RawRow) (v : Point) (k : ℕ) : Prop :=
  (a.arms.card = k ∧ a.singles = ∅ ∧ ∃ w ∈ a.missingPts, w ≠ v ∧
    (a.stars w).card = 2 ∧ ownsFive T a (footprint a (.inr (.inr w)))) ∨
  (a.arms.card = k+1 ∧ ∃ p ∈ a.arms, ∃ e, a.singles = {e} ∧ ownsFive T a (p ∪ e))

lemma arm_card_raw (hf : Valid f) (m : Mark) (i : Label) :
    (raw f m i).arms.card = (armSet f i).card :=
  card_image_iff.mpr (fun _ u _ v e =>
    support_inj f (by decide) hf (arm_mem f u).1 (arm_mem f v).1 e)

lemma tail_projection (hf : Valid f) (m : Mark) {v k} (h : Remainder5 f i v k) :
    tail5 (packed (allCherries f)) (raw f m i) v k := by
  obtain ⟨A,_,sz,h⟩ := h
  rw [tail5,arm_card_raw hf]
  rcases h with ⟨rfl',sp,w,hw,ne,c,o⟩|⟨p,hp,e,q,he,o⟩
  · refine Or.inl ⟨rfl' ▸ sz,card_eq_zero.mp sp,w,hw,ne,(bottom_count hf m i w).trans c,?_⟩
    have eq := footprint_eq f m i (.inr (.inr w))
    change footprint (raw f m i) (.inr (.inr w)) = blockAt f i w at eq
    rw [eq]
    exact own_projection hf m o
  · rw [e,card_erase_of_mem hp] at sz
    have pos := card_pos.mpr ⟨p,hp⟩
    exact Or.inr ⟨by omega,support p,mem_image_of_mem support hp,q,he,own_projection hf m o⟩

def batchShape (T : Blocks 15) (a : RawRow) : Prop :=
  regular5 T a ∨ ∃ v ∈ a.missingPts,
    (v ∈ a.marks ∧ (a.stars v).card = 3 ∧ tail5 T a v 1) ∨
    (v ∉ a.marks ∧ (a.stars v).card = 0 ∧ tail5 T a v 3) ∨
    (v ∉ a.marks ∧ (a.stars v).card = 1 ∧ a.arms.card = 4 ∧
      a.singles = ∅ ∧ a.missingPts.card = 1)

lemma regular_projection (hf : Valid f) (m : Mark) (h : ∃ S, ThreeBlocks f i S) :
    regular5 (packed (allCherries f)) (raw f m i) := by
  obtain ⟨S,a,b,c⟩ := h
  exact ⟨S,a,b,fun s hs => own_projection hf m (c s hs)⟩

theorem shape_projection (hf : Valid f) (h : Geometry31 f m i) :
    batchShape (packed (allCherries f)) (raw f m i) := by
  rcases h with ⟨_,r⟩|⟨v,hv,e⟩
  · exact Or.inl (regular_projection hf m r)
  refine Or.inr ⟨v,hv,?_⟩
  have mk : v ∈ (raw f m i).marks ↔ m v = i := by simp [raw]
  rw [mk,bottom_count hf,arm_card_raw hf]
  rcases e with ⟨a,b,_,d⟩|⟨a,b,_,d⟩|⟨a,b,_,d,e,g⟩
  · exact Or.inl ⟨a,b,tail_projection hf m d⟩
  · exact Or.inr (Or.inl ⟨a,b,tail_projection hf m d⟩)
  · exact Or.inr (Or.inr ⟨a,b,d,card_eq_zero.mp e,g⟩)

end A403799
