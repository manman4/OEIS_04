import A401266Lean.ShapeRecords
import A401266Lean.NineColumns

/-! The labels determine all blocks with two retained points. The resulting family is the full restriction, including blocks with three retained points. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}
variable {L : Points}

theorem pair_records (s : Sides V H a b c d X Y) (h : System V H)
    (hv : V.card = 23) (sy : S ⊆ Y) (lab : Points → ℕ)
    (ok : ∀ p ∈ unused (restrict H Y) S, lab p ∈ X ∧ p ∈ row H S (lab p)) :
    liftRows H (base a b X) S =
      (unused (restrict H Y) S).image (fun p => insert (lab p) p) := by
  ext t
  rw [lift_iff,mem_image]
  constructor
  · rintro ⟨i,hi,p,hp,rfl⟩
    have m := (label_iff s h hv sy).mpr ⟨i,hi,hp⟩
    have eq := (unique_labels s h hv sy m).unique (ok p m) ⟨label_in_X s sy hi hp,hp⟩
    exact ⟨p,m,by rw [eq]⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨lab p,mem_insert_of_mem (mem_insert_of_mem (ok p hp).1),p,(ok p hp).2,rfl⟩

theorem Layout.record (m : Layout Y (restrict H Y) D E w L) (s : Sides V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) :
    ∃ lab : Points → ℕ,
      (∀ p ∈ cross D E ∪ links w L, lab p ∈ X ∧ p ∈ row H (kept D E w) (lab p)) ∧
      restrict H (base a b X ∪ kept D E w) =
        restrict H X ∪ liftRows H (kept D E w) (base a b X) ∪
        (cross D E ∪ links w L).image (fun p => insert (lab p) p) ∪ inside D E w := by
  have o : Oriented V H a b c d Y X := Or.inr s
  obtain ⟨sy,_,_,_,_,_,_,ins,holes⟩ := m.1
  obtain ⟨lab,ok⟩ := assigned s h hv sy
  rw [restrict_again H sy] at ins
  refine ⟨lab,by rwa [← holes],?_⟩
  rw [assemble h,o.base_blocks h,pair_records s h hv sy lab ok,holes,ins]

theorem Layout.rows (m : Layout Y (restrict H Y) D E w L) (s : Sides V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) (hc : H.card = 83) :
    (∀ i ∈ D ∪ E, (row H (base a b X) i).card = 4) ∧ (row H (base a b X) w).card = 5 := by
  have o : Oriented V H a b c d Y X := Or.inr s
  obtain ⟨sy,_,_,_,_,deg,dw,_⟩ := m.1
  constructor
  · intro i hi
    rw [o.base_row h hv hc (sy (mem_insert_of_mem hi)),s.cy,deg i hi]
  · rw [o.base_row h hv hc (sy (mem_insert_self _ _)),s.cy,dw]

theorem witness_reindexed (sub : T ⊆ V) (eq : G = restrict H T) (inj : Function.Injective e)
    (hs : U ∈ targets (T.image e) (rename e G) 9) : 9 ≤ alpha V H := by
  obtain ⟨ut,fu,cu⟩ := mem_targets.mp hs
  have le := le_alpha ut fu
  rw [cu,alpha_rename inj,eq] at le
  exact le.trans (alpha_restrict_le sub)

end LastShapes

end A401266Lean
