import A401266Lean.TenMissing
import A401266Lean.PrefixChecks

/-! The rows labelled by the ten-point side partition the five free pairs except for the globally unused opposite edge, when both endpoints are outside. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace Sides
variable (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include s

theorem gap_mem :
    ({c,d} : Points) ∈ unused (restrict H X) W ↔ c ∈ W ∧ d ∈ W := by
  constructor
  · intro m
    have sub := (mem_powersetCard.mp (mem_filter.mp m).1).1
    exact ⟨sub (by simp),sub (by simp)⟩
  · rintro ⟨cx,dx⟩
    obtain ⟨p,v⟩ := mem_filter.mp s.opposite
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset cx (singleton_subset_iff.mpr dx),
      (mem_powersetCard.mp p).2⟩,fun _ m => v _ (mem_restrict.mp m).1⟩

include h hv
theorem demand (sw : W ⊆ X) :
    ∑ z ∈ Y, (row H W z).card = ((unused (restrict H X) W).erase {c,d}).card := by
  have away (z : ℕ) (hz : z ∈ Y) : z ∉ X := fun e => disjoint_left.mp s.dis e hz
  have sep : (Y : Set ℕ).PairwiseDisjoint (row H W) :=
    fun z hz _ _ ne => h.rows_disjoint (fun m => away z hz (sw m)) ne
  rw [← card_biUnion sep]
  congr 1
  ext p
  constructor
  · intro m
    obtain ⟨z,hz,mp⟩ := mem_biUnion.mp m
    obtain ⟨sub,sz,t⟩ := mem_row.mp mp
    have mx : p ∈ row H X z := mem_row.mpr ⟨sub.trans sw,sz,t⟩
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,sz⟩,
      (h.row_unused (away z hz) mx).2⟩⟩
    rintro rfl
    exact (mem_filter.mp s.opposite).2 _ t (subset_insert _ _)
  · intro m
    obtain ⟨ne,mp⟩ := mem_erase.mp m
    obtain ⟨z,⟨hz,he⟩,_⟩ := (s.side_label h hv sw mp).mp ne
    exact mem_biUnion.mpr ⟨z,hz,he⟩

end Sides


namespace TenModel
variable {e : ℕ → ℕ}
namespace Names
variable (n : Names H X D e) (s : Sides V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include n
include s h hv hc
theorem excess (out : d ∈ X \ D) (cy : (restrict H Y).card = 8) (floor14 : Min14 V H) :
    (∑ y ∈ Y, (degree (restrict H (coreSet a b Y D)) y - 3)) = if c ∈ D then 5 else 4 := by
  have stats := (s.fifteen_stats h hv hc n.block n.sum_five cy floor14).2.2
  have sum := sum_congr (s₁ := Y) (s₂ := Y) rfl (fun y hy => ((stats y hy).2.2).symm)
  have num : (unused (restrict H X) (X \ D)).card = 5 := by
    rw [n.holes_eq,rename,card_image_of_injective _ (image_injective n.inj),free_pairs.2.1]
  have gap := s.gap_mem (W := X \ D)
  rw [sum,s.demand h hv sdiff_subset]
  by_cases m : c ∈ D
  · have no : ({c,d} : Points) ∉ unused (restrict H X) (X \ D) :=
      fun e => (mem_sdiff.mp (gap.mp e).1).2 m
    rw [erase_eq_of_notMem no,num,if_pos m]
  · have mem := gap.mpr ⟨mem_sdiff.mpr ⟨s.ends (by simp),m⟩,out⟩
    rw [card_erase_of_mem mem,num,if_neg m]

end Names
end TenModel

end A401266Lean
