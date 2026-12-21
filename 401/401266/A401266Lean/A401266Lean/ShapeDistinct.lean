import A401266Lean.ShapeTests

/-! The label at a marked pair lies outside both endpoint rows. At any one selected vertex all incident marked pairs have distinct labels. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}
variable {L J I : Points} {lab : Points → ℕ}

theorem Labels.exclude (ok : Labels H X S G lab) (h : System V H) (sep : Disjoint S B)
    (xb : X ⊆ B) (m : T ∈ G) (xt : x ∈ T) (p : U ∈ row H B x) : lab T ∉ U :=
  h.label_not_endpoint sep (xb (ok T m).1) (ok T m).2 xt p

theorem Labels.unique (ok : Labels H X S G lab) (h : System V H) (sep : Disjoint S X)
    (m : T ∈ G) (n : U ∈ G) (xt : x ∈ T) (xu : x ∈ U) (eq : lab T = lab U) : T = U := by
  by_contra ne
  have u := (ok U n).2
  rw [← eq] at u
  exact h.labels_distinct (disjoint_right.mp sep (ok T m).1) (ok T m).2 u ne xt xu

theorem Labels.count (ok : Labels H X S G lab) (h : System V H) (sep : Disjoint S X)
    (marks : ∀ i ∈ J, ({x,i} : Points) ∈ G) (nx : x ∉ J) :
    (J.image (fun i => lab {x,i})).card = J.card := by
  apply card_image_of_injOn
  intro i hi j hj eq
  have same := ok.unique h sep (marks i hi) (marks j hj) (mem_insert_self _ _)
    (mem_insert_self _ _) eq
  have m : i ∈ ({x,j} : Points) := same ▸ (show i ∈ ({x,i} : Points) by simp)
  exact mem_singleton.mp ((mem_insert.mp m).resolve_left (fun e => nx (e ▸ hi)))

theorem cross_mem (di : x ∈ D) (ej : y ∈ E) : ({x,y} : Points) ∈ cross D E ∪ links w L :=
  mem_union_left _ (mem_biUnion.mpr ⟨x,di,mem_image.mpr ⟨y,ej,rfl⟩⟩)

theorem Pattern.extras (m : Pattern Y G D E w L) (h : System V H)
    (ok : Labels H X (kept D E w) (cross D E ∪ links w L) lab)
    (sep : Disjoint (kept D E w) X) (ey : y ∈ E) :
    (D.image (fun i => lab {y,i})).card = 3 := by
  rw [ok.count h sep _ (disjoint_right.mp m.2.2.1 ey),m.2.1]
  intro i hi
  rw [pair_comm]
  exact cross_mem hi ey

end LastShapes

end A401266Lean
