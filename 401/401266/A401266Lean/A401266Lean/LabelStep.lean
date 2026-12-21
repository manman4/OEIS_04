import A401266Lean.TenRebuild

/-! For any next free pair, its true label has a positive remaining count and neither endpoint has used that label. Removing the pair updates just this count and those two forbidden incidences. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace LabelStep

def left (H : Family) (W : Points) (F : Family) (z : ℕ) :=
  ((row H W z) ∩ F).card

def busy (H : Family) (W : Points) (F : Family) (z : ℕ) :=
  ((row H W z) \ F).biUnion id

variable {F : Family} {z : ℕ} {p : Points}

theorem step (h : System V H) (nz : z ∉ W) (hp : p ∈ F) (use : p ∈ row H W z) :
    0 < left H W F z ∧ Disjoint p (busy H W F z) ∧
    left H W (F.erase p) z + 1 = left H W F z ∧
    busy H W (F.erase p) z = p ∪ busy H W F z ∧
    ∀ u ≠ z, left H W (F.erase p) u = left H W F u ∧
      busy H W (F.erase p) u = busy H W F u := by
  have mem := mem_inter.mpr ⟨use,hp⟩
  refine ⟨card_pos.mpr ⟨p,mem⟩,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro x hx m
    obtain ⟨q,mq,xq⟩ := mem_biUnion.mp m
    obtain ⟨uq,nq⟩ := mem_sdiff.mp mq
    have ne : p ≠ q := fun e => nq (e ▸ hp)
    exact disjoint_left.mp (h.row_matching nz use uq ne) hx xq
  · have eq : row H W z ∩ F.erase p = (row H W z ∩ F).erase p := by
      ext; simp; tauto
    unfold left
    rw [eq,card_erase_add_one mem]
  · have eq : row H W z \ F.erase p = insert p (row H W z \ F) := by
      ext q; simp only [mem_sdiff,mem_erase,mem_insert]; grind
    unfold busy
    rw [eq,biUnion_insert]; rfl
  · intro u ne
    have no : p ∉ row H W u := fun m => disjoint_left.mp (h.rows_disjoint nz ne.symm) use m
    have eq : row H W u ∩ F.erase p = row H W u ∩ F := by ext q; simp only [mem_inter,mem_erase]; grind
    have eq' : row H W u \ F.erase p = row H W u \ F := by ext q; simp only [mem_sdiff,mem_erase]; grind
    unfold left busy
    rw [eq,eq']; exact ⟨rfl,rfl⟩

theorem initial (F : Family) (sub : row H W z ⊆ F) :
    left H W F z = (row H W z).card ∧ busy H W F z = ∅ := by
  simp [left,busy,inter_eq_left.mpr sub,sdiff_eq_empty_iff_subset.mpr sub]

theorem finished (H : Family) (W : Points) (z : ℕ) :
    left H W ∅ z = 0 ∧ busy H W ∅ z = (row H W z).biUnion id := by
  simp [left,busy]

end LabelStep

end A401266Lean
