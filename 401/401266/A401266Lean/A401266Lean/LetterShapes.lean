import A401266Lean.LetterWeights

/-! Nonempty edge sets on the four letters. The first six representatives
are triangle-free. The last four have a triangle on 0,1,2. -/

namespace A401266Lean.FourLetters
open Finset

def shapes : Family :=
  {{(edge 0 1)},
   {(edge 0 1),(edge 2 3)},
   {(edge 0 1),(edge 0 2)},
   {(edge 0 1),(edge 0 2),(edge 0 3)},
   {(edge 0 2),(edge 0 1),(edge 1 3)},
   {(edge 0 1),(edge 0 2),(edge 1 3),(edge 2 3)},
   {(edge 0 1),(edge 0 2),(edge 1 2)},
   {(edge 0 1),(edge 0 2),(edge 1 2),(edge 0 3)},
   {(edge 0 1),(edge 0 2),(edge 1 2),(edge 0 3),(edge 1 3)},
   {(edge 0 1),(edge 0 2),(edge 1 2),(edge 0 3),(edge 1 3),(edge 2 3)}}

theorem ten_shapes : shapes.card = 10 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem shape_cover : ∀ F ∈ E.powerset, F ≠ ∅ →
    ∃ q ∈ orders, F.image (act q) ∈ shapes := by decide +kernel

theorem move_edges : ∀ q ∈ orders, E.image (act q) = E := by decide +kernel

theorem normalize_edges {S : Points} (hs : S ⊆ V) (hf : Free blocks S) (he : E ∩ S ≠ ∅) :
    ∃ U ⊆ V, Free blocks U ∧ U.card = S.card ∧ E ∩ U ∈ shapes := by
  obtain ⟨q,hq,h⟩ := shape_cover _ (mem_powerset.mpr inter_subset_left) he
  obtain ⟨hu,hfu,hc⟩ := move_free hq hs hf
  rw [image_inter _ _ (action_inj hq),move_edges _ hq] at h
  exact ⟨_,hu,hfu,hc,h⟩

end A401266Lean.FourLetters
