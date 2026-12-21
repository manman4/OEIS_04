import A401266Lean.LetterGroups
import A401266Lean.LetterFewEdges
import A401266Lean.LetterForests
import A401266Lean.LetterTriangles
import A401266Lean.LetterEmpty

/-! Combine the three branches for the 22-point construction. -/

namespace A401266Lean.FourLetters
open Finset

def Strict (S : Points) := ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
  edge i j ∈ S → r S i + r S j ≤ 2

set_option maxHeartbeats 3000000 in
theorem shape_bound {S : Points} (hs : S ⊆ V) (hf : Free blocks S)
    (hl : Strict S) (hsh : E ∩ S ∈ shapes) : S.card ≤ 8 := by
  let w := mark S
  have h := laws hf
  have sel (x : ℕ) (hx : x ∈ E ∩ S) : w x = 1 := if_pos (mem_inter.mp hx).2
  have l01 (he : (edge 0 1) ∈ E ∩ S) : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) ≤ 2 := by
    simpa only [card_r0,card_r1] using
      hl 0 (by decide) 1 (by decide) (by decide) (mem_inter.mp he).2
  have l02 (he : (edge 0 2) ∈ E ∩ S) : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 2 := by
    simpa only [card_r0,card_r2] using
      hl 0 (by decide) 2 (by decide) (by decide) (mem_inter.mp he).2
  have l03 (he : (edge 0 3) ∈ E ∩ S) : (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2 := by
    simpa only [card_r0,card_r3] using
      hl 0 (by decide) 3 (by decide) (by decide) (mem_inter.mp he).2
  have l12 (he : (edge 1 2) ∈ E ∩ S) : (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) + (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) ≤ 2 := by
    simpa only [card_r1,card_r2] using
      hl 1 (by decide) 2 (by decide) (by decide) (mem_inter.mp he).2
  have l13 (he : (edge 1 3) ∈ E ∩ S) : (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2 := by
    simpa only [card_r1,card_r3] using
      hl 1 (by decide) 3 (by decide) (by decide) (mem_inter.mp he).2
  have l23 (he : (edge 2 3) ∈ E ∩ S) : (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) + (w (arr 3 0) + w (arr 3 1) + w (arr 3 2)) ≤ 2 := by
    simpa only [card_r2,card_r3] using
      hl 2 (by decide) 3 (by decide) (by decide) (mem_inter.mp he).2
  rw [size_split hs,card_vertices,card_arrows]
  simp only [shapes,mem_insert,mem_singleton] at hsh
  rcases hsh with he|he|he|he|he|he|he|he|he|he
  · rw [he, show ({(edge 0 1)} : Points).card = 1 by decide]
    exact single_bound h
      (sel _ (by rw [he]; decide)) (l01 (by rw [he]; decide))
  · rw [he, show ({(edge 0 1),(edge 2 3)} : Points).card = 2 by decide]
    exact matching_bound h
      (sel _ (by rw [he]; decide)) (l01 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l23 (by rw [he]; decide))
  · rw [he, show ({(edge 0 1),(edge 0 2)} : Points).card = 2 by decide]
    exact adjacent_bound h
      (sel _ (by rw [he]; decide)) (l01 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l02 (by rw [he]; decide))
  · rw [he, show ({(edge 0 1),(edge 0 2),(edge 0 3)} : Points).card = 3 by decide]
    exact star_bound h
      (sel _ (by rw [he]; decide)) (l01 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l02 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l03 (by rw [he]; decide))
  · rw [he, show ({(edge 0 2),(edge 0 1),(edge 1 3)} : Points).card = 3 by decide]
    exact path_bound h
      (sel _ (by rw [he]; decide)) (l02 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l01 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l13 (by rw [he]; decide))
  · rw [he, show ({(edge 0 1),(edge 0 2),(edge 1 3),(edge 2 3)} : Points).card = 4 by decide]
    exact square_bound h
      (sel _ (by rw [he]; decide)) (l01 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l02 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l13 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l23 (by rw [he]; decide))
  · rw [he, show ({(edge 0 1),(edge 0 2),(edge 1 2)} : Points).card = 3 by decide]
    exact triangle_bound h
      (sel _ (by rw [he]; decide)) (l01 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l02 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l12 (by rw [he]; decide))
  · rw [he, show ({(edge 0 1),(edge 0 2),(edge 1 2),(edge 0 3)} : Points).card = 4 by decide]
    exact pendant_bound h
      (sel _ (by rw [he]; decide)) (l01 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l02 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l12 (by rw [he]; decide))
      (sel _ (by rw [he]; decide))
  · rw [he, show ({(edge 0 1),(edge 0 2),(edge 1 2),(edge 0 3),(edge 1 3)} : Points).card = 5 by decide]
    exact diamond_bound h
      (sel _ (by rw [he]; decide)) (l01 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l02 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l12 (by rw [he]; decide))
      (sel _ (by rw [he]; decide))
      (sel _ (by rw [he]; decide))
  · rw [he, show ({(edge 0 1),(edge 0 2),(edge 1 2),(edge 0 3),(edge 1 3),(edge 2 3)} : Points).card = 6 by decide]
    exact completeGraph_bound h
      (sel _ (by rw [he]; decide)) (l01 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l02 (by rw [he]; decide))
      (sel _ (by rw [he]; decide)) (l12 (by rw [he]; decide))
      (sel _ (by rw [he]; decide))
      (sel _ (by rw [he]; decide))
      (sel _ (by rw [he]; decide))

theorem bound_free {S : Points} (hs : S ⊆ V) (hf : Free blocks S) : S.card ≤ 8 := by
  by_cases he : E ∩ S = ∅
  · exact no_edges hs hf he
  obtain ⟨U,hu,hfu,hc,hsh⟩ := normalize_edges hs hf he
  rw [← hc]
  rcases branches hfu with ⟨i,hi,j,hj,hn,hij,hr⟩ | ⟨_,hl⟩ | h0
  · exact tight_bound hu hfu hi hj hn hij hr
  · exact shape_bound hu hfu hl hsh
  · exact no_edges hu hfu h0

def cycleWitness : Points := {0,1,2,3,arr 0 1,arr 1 2,arr 2 3,arr 3 0}

theorem witness : cycleWitness ⊆ V ∧ Free blocks cycleWitness ∧ cycleWitness.card = 8 := by
  unfold Free
  decide +kernel

theorem independence : alpha V blocks = 8 := by
  apply le_antisymm
  · exact alpha_le.mpr fun _ hs hf => bound_free hs hf
  · exact (le_alpha_iff system).mpr ⟨_,witness⟩

theorem twenty_two_upper : f 22 ≤ 8 := by
  have h := f_le_alpha system
  rw [point_types.2.2.2.2.2.2,independence] at h
  exact h

end A401266Lean.FourLetters
