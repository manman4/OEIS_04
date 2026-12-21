import A401266Lean.ShapeClasses

/-! The subfamily on the retained points and the pairs needing labels in the base are separate data. A pair can be covered by a block whose third point is not retained. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}

def kept (D E : Points) (w : ℕ) := insert w (D ∪ E)
def cross (D E : Points) : Family := D.biUnion fun i => E.image fun j => ({i,j} : Points)
def links (w : ℕ) (L : Points) : Family := L.image fun i => ({w,i} : Points)
def inside (D E : Points) (w : ℕ) : Family :=
  if E.card = 2 then {D,insert w E} else {D}

def Pattern (Y : Points) (G : Family) (D E : Points) (w : ℕ) (L : Points) : Prop :=
  kept D E w ⊆ Y ∧ D.card = 3 ∧ Disjoint D E ∧ w ∉ D ∪ E ∧
  ((E.card = 2 ∧ ∃ p ∈ D, L = {p}) ∨ (E.card = 3 ∧ L = E)) ∧
  (∀ i ∈ D ∪ E, degree G i = 2) ∧ degree G w = 3 ∧
  restrict G (kept D E w) = inside D E w ∧
  unused G (kept D E w) = cross D E ∪ links w L

theorem patterns : Pattern points star sd se 9 {0} ∧ Pattern points tri td te 9 te := by
  unfold Pattern
  decide +kernel

theorem unused_image (inj : Function.Injective e) :
    unused (rename e G) (S.image e) = rename e (unused G S) := by
  ext p
  have test (q : Points) : q.image e ∈ unused (rename e G) (S.image e) ↔ q ∈ unused G S := by
    simp only [unused,mem_filter,mem_powersetCard,image_subset_image_iff inj,
      card_image_of_injective _ inj,rename,forall_mem_image]
  constructor
  · intro m
    obtain ⟨q,_,rfl⟩ := subset_image_iff.mp (mem_powersetCard.mp (mem_filter.mp m).1).1
    exact mem_image_of_mem _ ((test q).mp m)
  · intro m
    obtain ⟨q,hq,rfl⟩ := mem_image.mp m
    exact (test q).mpr hq

theorem mem_cross {p : Points} :
    p ∈ cross D E ↔ ∃ i ∈ D, ∃ j ∈ E, ({i,j} : Points) = p := by
  simp only [cross,mem_biUnion,mem_image]

theorem cross_image :
    rename e (cross D E) = cross (D.image e) (E.image e) := by
  ext p
  simp only [rename,mem_image,mem_cross]
  constructor
  · rintro ⟨q,⟨i,di,j,ej,rfl⟩,rfl⟩
    exact ⟨_,⟨i,di,rfl⟩,_,⟨j,ej,rfl⟩,by simp⟩
  · rintro ⟨_,⟨i,di,rfl⟩,_,⟨j,ej,rfl⟩,rfl⟩
    exact ⟨_,⟨i,di,j,ej,rfl⟩,by simp⟩

theorem Pattern.map {L : Points} (m : Pattern Y G D E w L) (inj : Function.Injective e) :
    Pattern (Y.image e) (rename e G) (D.image e) (E.image e) (e w) (L.image e) := by
  obtain ⟨sub,dc,sep,wo,shape,deg,dw,ins,holes⟩ := m
  have tr : kept (D.image e) (E.image e) (e w) = (kept D E w).image e := by
    simp [kept,image_union]
  unfold Pattern
  rw [tr,← image_union,restriction inj,unused_image inj,ins,holes,
    card_image_of_injective _ inj,card_image_of_injective _ inj,degree_map inj]
  refine ⟨image_mono _ sub,dc,?_,?_,?_,?_,dw,?_,?_⟩
  · rw [disjoint_iff_inter_eq_empty,← image_inter _ _ inj,disjoint_iff_inter_eq_empty.mp sep]
    simp
  · simpa [mem_image,inj.eq_iff] using wo
  · rcases shape with ⟨c,p,hp,rfl⟩|⟨c,rfl⟩
    · exact .inl ⟨c,e p,mem_image_of_mem _ hp,by simp⟩
    · exact .inr ⟨c,rfl⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (degree_map inj G j).trans (deg j hj)
  · unfold inside
    rw [card_image_of_injective _ inj]
    split <;> simp [rename]
  · rw [show rename e (cross D E ∪ links w L) =
        rename e (cross D E) ∪ rename e (links w L) from image_union _ _,cross_image]
    simp [links,rename,image_image,Function.comp_def]

end LastShapes

end A401266Lean
