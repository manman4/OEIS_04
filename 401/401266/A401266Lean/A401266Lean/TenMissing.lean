import A401266Lean.TenPairs
import A401266Lean.TenModes

/-! The two endpoints of the opposite edge have exactly two missing partners each. Other points of the eleven-point side have none. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace Sides
variable (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include s
include h hv hc

theorem missing_first : missingPartners V H c = {b,d} := by
  have o : Oriented V H a b c d X Y := Or.inl s
  have cx : c ∈ X := s.ends (by simp)
  have dx : d ∈ X := s.ends (by simp)
  have vac := (h.low_degree hv hc ((o.low_iff cx).mpr (by simp))).2
  have bd : b ≠ d := fun e => o.root_away dx (by simp [e])
  have bc : b ∈ missingPartners V H c := (h.unused_iff (o.inside cx)).mpr
    (by rw [pair_comm]; exact s.second)
  have dc : d ∈ missingPartners V H c := (h.unused_iff (o.inside cx)).mpr s.opposite
  symm
  exact eq_of_subset_of_card_le (insert_subset bc (singleton_subset_iff.mpr dc))
    (by rw [vac,card_eq_two.mpr ⟨_,_,bd,rfl⟩])

theorem missing_second : missingPartners V H d = {a,c} := s.exchange.missing_first h hv hc

omit hc in
theorem missing_other (hx : x ∈ X) (nx : x ∉ ({c,d} : Points)) :
    missingPartners V H x = ∅ := by
  have o : Oriented V H a b c d X Y := Or.inl s
  have hf : x ∈ fullPoints V H := by
    by_contra n
    exact nx ((o.low_iff hx).mp (mem_sdiff.mpr ⟨o.inside hx,n⟩))
  apply eq_empty_iff_forall_notMem.mpr
  intro y m
  obtain ⟨ne,yv⟩ := mem_erase.mp (mem_sdiff.mp m).1
  exact (mem_sdiff.mp m).2 ((h.neighbor_iff ne).mpr (h.full_used hv hf yv ne))

end Sides

end A401266Lean
