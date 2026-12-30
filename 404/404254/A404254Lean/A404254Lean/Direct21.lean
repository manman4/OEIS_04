import A404254Lean.AllParts
import A404254Lean.LargeB

/-! The direct 21-vertex proof uses no external enumeration. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

variable {V C R T : Vertices}

namespace FarPair
variable (h : G.FarPair V C R u v) (n : C.card = 3)
include h n

theorem oneColored (mi : i ∈ C) :
    (colored G C R ∩ partAt G C R i).card ≤ 1 := by
  apply card_le_one.mpr
  intro l ml r mr
  obtain ⟨cl,pl⟩ := mem_inter.mp ml
  obtain ⟨cr,pr⟩ := mem_inter.mp mr
  by_contra d
  have e := (h.allPartEdges n mi).2 pl pr d
  obtain ⟨w',mw,lw,rw'⟩ := h.shareFull n cl cr
  have f := free_three_iff.mp (h.groupFree n mi)
  exact f ⟨l,mem_insert_of_mem (mem_union_right _ pl),
    r,mem_insert_of_mem (mem_union_right _ pr),
    w',mem_insert_of_mem (mem_union_left _ mw),e,lw,rw'⟩

theorem ruleOutThree : False := by
  let f := fun i => colored G C R ∩ partAt G C R i
  have sub : colored G C R ⊆ C.biUnion f := by
    intro l ml
    obtain ⟨i',mi,p'⟩ := mem_biUnion.mp (h.palette n ml)
    exact mem_biUnion.mpr ⟨i',mi,mem_inter.mpr ⟨ml,p'⟩⟩
  have d := (h.manyColored n).trans
    ((card_le_card sub).trans (familyLimit C f 1 (fun _ mi => h.oneColored n mi)))
  rw [n] at d
  omega

end FarPair

theorem atMostTwoCommon (n : V.card = 21) (g : G.free V 5) (a' : G.hits V 7) :
    G.commonMissLE V 2 := by
  intro x' mx y' my d off
  let C' := G.miss V x' ∩ G.miss V y'
  have h : G.FarPair V C' (V \ insert x' (insert y' C')) x' y' :=
    ⟨n,g,a',mx,my,⟨d,off⟩,rfl,rfl⟩
  have b' : C'.card ≤ 3 := atMostThreeCommon n g a' _ mx _ my d off
  have e : C'.card ≠ 3 := h.ruleOutThree
  change C'.card ≤ 2
  omega

end A404254Lean.Graph

namespace A404254Lean

theorem lower_twenty_one_direct : 7 ≤ F 21 :=
  direct_reduction fun _ _ n g a =>
    ⟨Graph.degreeEleven n g a,Graph.atMostTwoCommon n g a⟩

theorem twenty_one_exact : F 21 = 7 :=
  Nat.le_antisymm upper_twenty_one lower_twenty_one_direct

end A404254Lean
