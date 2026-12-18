import A403799Lean.Tomita

/-! Coverage by growing representatives of smaller parallel families. -/
namespace A403799
open Finset

def parentSize (n : ℕ) := if n = 3 then 2 else if n = 7 then 6 else 3

def PartialFamily (F : Bundle) : Prop :=
  (∀ A ∈ F, A.card = 5 ∧ A.biUnion id = univ ∧ ∀ s ∈ A, s.card = 3) ∧
  Set.Pairwise (↑F : Set (Blocks 15)) (fun A B => ∀ s ∈ A, ∀ t ∈ B, Compatible s t)

lemma partial_of_subset {f : Paint} (hf : Valid f) {H : Bundle}
    (sub : H ⊆ classes f) : PartialFamily H := by
  have h := parallel_projection hf
  exact ⟨fun A ha => h.parts A (sub ha),
    fun _ ha _ hb ne => h.separate (sub ha) (sub hb) ne⟩

lemma family_trans (p q : Equiv.Perm Point) (F : Bundle) :
    relabelFamily (p.trans q) F = relabelFamily q (relabelFamily p F) := by
  simp only [relabelFamily,image_image]
  exact image_congr (fun A _ => relabel_trans p q A)

/-- Two parallel classes admit the two alternating cycle shapes
used for seed generation. Multiple encodings of a triangle must not
add rows or columns to the incidence matrix. -/
def PairSeed (H : Bundle) : Prop :=
  ∃ A B : Finset (PairSet 15), H = {packed A,packed B} ∧
    (packed A).card = A.card ∧ (packed B).card = B.card ∧
    ∃ a b : Cell → Cell, ∃ L,
      let Z := (A ×ˢ B).filter fun z => Disjoint (support z.1) (support z.2)
      MatchingOn Z a ∧ MatchingOn Z b ∧
      (∀ z ∈ Z, (a z).1 = z.1 ∧ (b z).2 = z.2) ∧ Rings a b Z L ∧ TwoShapes L

theorem seed_projection {f : Paint} (hf : Valid f) {H : Bundle}
    (sub : H ⊆ classes f) (size : H.card = 2) : PairSeed H := by
  obtain ⟨A,B,ne,rfl⟩ := card_eq_two.mp size
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub (show A ∈ ({A,B} : Bundle) by simp))
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub (show B ∈ ({packed (armSet f i),B} : Bundle) by simp))
  have dist : i ≠ j := by rintro rfl; exact ne rfl
  have counts (k) : (packed (armSet f k)).card = (armSet f k).card :=
    card_image_iff.mpr (fun _ u _ v e =>
      support_inj f (by decide) hf (arm_mem f u).1 (arm_mem f v).1 e)
  exact ⟨_,_,rfl,counts i,counts j,pair_types hf i hi j hj dist⟩

/-- The six-class branch takes all remaining triangles exactly when
there are five. No sixth residual candidate can coexist with a
completion to seven classes. -/
def ForcedLast (A H : Bundle) : Prop :=
  H.card = 7 → (extraPool A).card = 5 ∧ H = insert (extraPool A) A

theorem forced_projection {f : Paint} (hf : Valid f) {A H : Bundle}
    (sub : H ⊆ classes f) (ac : A ⊆ H) (cnt : A.card = parentSize H.card) :
    ForcedLast A H := by
  intro n
  have limit := (parallel_projection hf).size.2
  have eq := eq_of_subset_of_card_le sub (by omega)
  have seven : (full f).card = 7 := by rw [← class_count hf,← eq,n]
  have six : A.card = 6 := by simp [cnt,n,parentSize]
  have diff : (H \ A).card = 1 := by rw [card_sdiff_of_subset ac]; omega
  obtain ⟨C,hC⟩ := card_eq_one.mp diff
  obtain ⟨ch,ca⟩ := mem_sdiff.mp (show C ∈ H \ A by rw [hC]; simp)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub ch)
  let g := fun j => packed (armSet f j)
  have inj : Set.InjOn g ↑(full f) := card_image_iff.mp (class_count hf)
  have member (j) (hj : j ∈ full f) : g j ∈ A ↔ j ≠ i := by
    refine ⟨fun a e => ca (e ▸ a : g i ∈ A),fun ne => ?_⟩
    by_contra bad
    have inH : g j ∈ H := by rw [eq]; exact mem_image_of_mem g hj
    have one := mem_sdiff.mpr (show g j ∈ H ∧ g j ∉ A from ⟨inH,bad⟩)
    rw [hC,mem_singleton] at one
    exact ne (inj hj hi one)
  have pool : extraPool A = residual f i := by
    ext s
    simp only [extraPool,residual,mem_filter]
    apply and_congr_right
    intro _
    constructor
    · intro ok j hj p hp
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      exact ok _ (mem_biUnion.mpr ⟨g j,(member j mem).mpr ne,mem_image_of_mem support hp⟩)
    · intro ok t ht
      obtain ⟨D,da,td⟩ := mem_biUnion.mp ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub (ac da))
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (show t ∈ g j from td)
      exact ok j (mem_erase.mpr ⟨(member j hj).mp da,hj⟩) p hp
  obtain ⟨same,sz⟩ := seventh hf seven i hi
  rw [pool]
  refine ⟨sz,?_⟩
  rw [same]
  have u := sdiff_union_of_subset ac
  rw [hC,singleton_union] at u
  exact u.symm

/-- The omitted pair in a key consists of two distinct classes.
Both must be restored before comparing the full families. -/
def KeyMatch (F G : Bundle) : Prop :=
  ∃ (p q : Equiv.Perm Point) (x y : Blocks 15) (A : Bundle),
    x ≠ y ∧ x ∉ A ∧ y ∉ A ∧
    relabelFamily p F = insert x (insert y A) ∧
    relabelFamily q G = insert x (insert y A)

/-- The pair seeds are included in reps. Only supersets of stored
parents need to be checked at each growth step. -/
structure Catalogue (reps : Finset Bundle) : Prop where
  pair : ∀ F, PartialFamily F → F.card = 2 → PairSeed F → ∃ p : Equiv.Perm Point, relabelFamily p F ∈ reps
  grow : ∀ A ∈ reps, ∀ H, PartialFamily H → A ⊆ H → A.card = parentSize H.card →
    3 ≤ H.card → H.card ≤ 7 → ForcedLast A H → ∃ G ∈ reps, KeyMatch H G

theorem catalogue_complete {f : Paint} (hf : Valid f) {reps : Finset Bundle}
    (cat : Catalogue reps) (H : Bundle) (sub : H ⊆ classes f)
    (lo : 2 ≤ H.card) (hi : H.card ≤ 7) :
    ∃ p : Equiv.Perm Point, relabelFamily p H ∈ reps := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases eq : H.card = 2
    · exact cat.pair H (partial_of_subset hf sub) eq (seed_projection hf sub eq)
    have d : 2 ≤ parentSize H.card ∧ parentSize H.card < H.card := by
      unfold parentSize
      split_ifs <;> omega
    obtain ⟨S,hs,cnt⟩ := exists_subset_card_eq d.2.le
    have ss : S ⊂ H := ⟨hs, fun rev => by have := card_le_card rev; omega⟩
    obtain ⟨p,hp⟩ := ih S ss (hs.trans sub) (by omega) (by omega)
    have ext := extend_relabel (p := p) hs rfl
    have sa := (extend_relabel (p := p) (Subset.refl S) rfl).2
    have sub' : relabelFamily p H ⊆ classes (push p f) := by
      rw [push_classes]
      exact image_mono _ sub
    obtain ⟨G,hG,q,r,_,_,_,_,_,_,l,u⟩ :=
      cat.grow _ hp _ (partial_of_subset (push_valid p f hf) sub') ext.1
        (by rw [ext.2,sa,cnt]) (by rw [ext.2]; omega) (by rw [ext.2]; omega)
        (forced_projection (push_valid p f hf) sub' ext.1 (by rw [ext.2,sa,cnt]))
    refine ⟨p.trans (q.trans r.symm),?_⟩
    rw [family_trans,family_collision l u rfl]
    exact hG

end A403799
