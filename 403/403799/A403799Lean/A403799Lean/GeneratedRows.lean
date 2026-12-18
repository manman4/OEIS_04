import A403799Lean.Peeling
import A403799Lean.Verification

/-! Components and rows indexed only by sets of vertices. A triangle
has no distinguished centre in the search input. -/
namespace A403799
open Finset

abbrev Face := Finset Point
abbrev Tile := Face ⊕ (Face ⊕ Point)
abbrev Label := Fin 13

structure RawRow where
  arms : Blocks 15
  singles : Blocks 15
  missingPts : Finset Point
  stars : Point → Blocks 15
  marks : Finset Point

def raw (f : Paint) (m : Mark) (i : Label) : RawRow :=
  ⟨packed (armSet f i), loose f i, holes f i, fun v => packed (bottoms f i v),
    univ.filter fun v => m v = i⟩

def pieces (a : RawRow) : Finset Tile :=
  a.arms.disjSum (a.singles.disjSum a.missingPts)

def footprint (a : RawRow) : Tile → Face :=
  Sum.elim id (Sum.elim id fun v => insert v ((a.stars v).biUnion id))

def eraseCentre : Part → Tile := Sum.map support id

def weight (a : RawRow) := ∑ v, (a.stars v).card
def uCost (a : RawRow) := a.missingPts.card - a.marks.card
def xCost (a : RawRow) := weight a - 2*a.marks.card
def cost3 (a : RawRow) := a.marks.card + 2*uCost a + xCost a + a.singles.card

def allowedTile (T X W : Blocks 15) (r D : ℕ) (a : RawRow) : Tile → Prop
  | .inl s => s ∈ X
  | .inr (.inl e) => e ∈ W
  | .inr (.inr v) =>
    let j := (a.stars v).card
    (∀ s ∈ a.stars v, s ∈ T ∧ v ∈ s) ∧
    (footprint a (.inr (.inr v))).card = 1 + 2*j ∧
    (v ∈ a.marks → 2 ≤ j ∧ j ≤ 2+r ∧ j-1 ≤ 3*D) ∧
    (v ∉ a.marks → 1 ≤ r ∧ j ≤ r ∧ j+2 ≤ 3*D)

def firstFree (C : Finset Point) (v : Point) := ∀ w ∈ C, v ≤ w

structure Generated (T X W : Blocks 15) (r D : ℕ) (a : RawRow) : Prop where
  marked : a.marks ⊆ a.missingPts
  unused : ∀ v, v ∉ a.missingPts → a.stars v = ∅
  branch : Peels (fun p v => v ∈ footprint a p) (allowedTile T X W r D a)
    firstFree (pieces a) univ
  budget : uCost a ≤ r ∧ xCost a ≤ r ∧ ∃ d, 1 ≤ d ∧ d ≤ D ∧ cost3 a = 3*d

variable {f : Paint} {m : Mark}

lemma bottom_count (hf : Valid f) (m : Mark) (i : Label) (v : Point) :
    ((raw f m i).stars v).card = baseCount f v i := by
  change ((bottoms f i v).image support).card = (bottoms f i v).card
  apply card_image_iff.mpr
  intro p hp q hq eq
  exact support_inj f (by decide) hf
    (mem_biUnion.mpr ⟨v,mem_univ _,(mem_filter.mp hp).1⟩)
    (mem_biUnion.mpr ⟨v,mem_univ _,(mem_filter.mp hq).1⟩) eq

lemma raw_costs (hf : Valid f) (hm : Marked f m) (i : Label) :
    uCost (raw f m i) = unmarked f m i ∧ xCost (raw f m i) = excess f m i ∧
    cost3 (raw f m i) = 3 * defect f m i := by
  have x : xCost (raw f m i) = excess f m i := by
    simp only [xCost,weight,bottom_count hf]
    rfl
  refine ⟨rfl,x,?_⟩
  rw [cost3,x,(row_budget f m hf hm i).2.1]
  rfl

lemma erase_parts (f : Paint) (m : Mark) (i : Label) :
    pieces (raw f m i) = (parts f i).image eraseCentre := by
  ext p
  constructor
  · rcases p with s|e
    · intro h
      have hx : s ∈ (armSet f i).image support := by simpa [pieces,raw,packed] using h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨.inl p,by simp [parts,hp],rfl⟩
    · intro h
      exact mem_image.mpr ⟨.inr e,by simpa [parts,pieces,raw] using h,rfl⟩
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rcases p with a|b
    · have ha : a ∈ armSet f i := by simpa [parts] using hp
      change Sum.inl (support a) ∈ pieces (raw f m i)
      simpa [pieces,raw,packed] using (mem_image_of_mem support ha : support a ∈ (armSet f i).image support)
    · change Sum.inr b ∈ pieces (raw f m i)
      simpa [parts,pieces,raw] using hp

lemma footprint_eq (f : Paint) (m : Mark) (i : Label) (p : Part) :
    footprint (raw f m i) (eraseCentre p) = region f i p := by
  rcases p with a|e|v
  · rfl
  · rfl
  · change insert v (((bottoms f i v).image support).biUnion id) = insert v (fan f i v)
    rw [image_biUnion]
    rfl

lemma raw_partition (hf : Valid f) (m : Mark) (i : Label) :
    Exact (pieces (raw f m i)) (fun p v => v ∈ footprint (raw f m i) p) := by
  rw [erase_parts]
  exact image_cover (row_partition hf i) eraseCentre _
    (fun p _ x => by simp only [footprint_eq])

end A403799
