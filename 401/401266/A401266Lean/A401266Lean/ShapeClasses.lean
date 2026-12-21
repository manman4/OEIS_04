import A401266Lean.ShapeCaps

/-! Two different classes are distinguished by the three non-neighbours of the unique degree-three point. Only the upper bound on the number of classes is supplied by enumeration. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}

theorem image_gap (inj : Function.Injective e) :
    gaps (Y.image e) (rename e G) (e w) = (gaps Y G w).image e := by
  have atImage (i : ℕ) : e i ∈ gaps (Y.image e) (rename e G) (e w) ↔ i ∈ gaps Y G w := by
    simp only [gaps,mem_filter,mem_erase,ne_eq,inj.eq_iff]
    have inside : e i ∈ Y.image e ↔ i ∈ Y := by simp [mem_image,inj.eq_iff]
    have pair (t : Points) : ({e w,e i} : Points) ⊆ t.image e ↔ ({w,i} : Points) ⊆ t := by
      simpa using (image_subset_image_iff inj (s := ({w,i} : Points)) (t := t))
    simp only [inside,rename,forall_mem_image,pair]
  ext z
  constructor
  · intro m
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_erase.mp (mem_filter.mp m).1).2
    exact mem_image_of_mem e ((atImage i).mp m)
  · intro m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    exact (atImage i).mpr hi

theorem noniso : ¬ Iso points star points tri := by
  rintro ⟨e,ps,gs⟩
  have p : e 9 ∈ points := ps ▸ (mem_image_of_mem e (show 9 ∈ points by decide))
  have deg := degree_map e.injective star 9
  rw [gs,models.2.2.2.2 _ p,models.1.2.2.2 _ (by decide),if_pos rfl] at deg
  have fix : e 9 = 9 := by split at deg <;> omega
  have eq := image_gap (Y := points) (G := star) (w := 9) e.injective
  rw [ps,gs,fix] at eq
  apply gap_test.2.2.2
  rw [eq,← gs]
  exact mem_image_of_mem _ gap_test.2.2.1

def Regular (V : Points) (H : Family) : Prop :=
  System V H ∧ V.card = 10 ∧ H.card = 7 ∧ SideLayers.Local V H ∧ alpha V H = 6 ∧
  ∃ z ∈ V, ∀ i ∈ V, degree H i = if i = z then 3 else 2

theorem regular (m : checked G) (bound : caps G)
    (six : ∃ s ∈ points.powersetCard 6, restrict G s = ∅) : Regular points G :=
  ⟨systems m,by decide,m.1,bound.local_bound,bound.independence (systems m) six,
    9,by decide,m.2.2.2⟩

def AtMostTwo : Prop :=
  ∀ V H W M Y G, Regular V H → Regular W M → Regular Y G →
    Iso V H W M ∨ Iso V H Y G ∨ Iso W M Y G

theorem classify (count : AtMostTwo) (g : Regular Y G) :
    Iso points star Y G ∨ Iso points tri Y G :=
  (count _ _ _ _ _ _ (regular models.1 model_caps.1 free_six.1)
    (regular models.2 model_caps.2 free_six.2) g).resolve_left noniso

end LastShapes

end A401266Lean
