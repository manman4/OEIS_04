import A401266Lean.LetterWeights

/-! Normalize an edge whose two endpoints have combined outdegree three. -/

namespace A401266Lean.FourLetters
open Finset

def fan : Points := {edge 0 1, arr 0 1, arr 0 2, arr 0 3}
def fork : Points := {edge 0 1, arr 0 1, arr 0 2, arr 1 2}
def splitFan : Points := {edge 0 1, arr 0 1, arr 1 2, arr 1 3}

def six := outgoing 0 ∪ outgoing 1

theorem send_edge : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
    ∃ q ∈ orders, act q (edge i j) = edge 0 1 ∧
      (outgoing i ∪ outgoing j).image (act q) = six := by decide +kernel

theorem send_three : ∀ T ∈ six.powersetCard 3,
    (∀ p ∈ forbidden 0 1 2 3, ¬ p ⊆ T) →
    ∃ q ∈ orders, act q (edge 0 1) = edge 0 1 ∧
      (insert (edge 0 1) T).image (act q) ∈ ({fan,fork,splitFan} : Family) := by
  decide +kernel

theorem normalize_tight {S : Points} (hs : S ⊆ V) (hf : Free blocks S)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hn : i ≠ j)
    (he : edge i j ∈ S) (hr : r S i + r S j = 3) :
    ∃ U ⊆ V, Free blocks U ∧ U.card = S.card ∧
      (fan ⊆ U ∨ fork ⊆ U ∨ splitFan ⊆ U) := by
  obtain ⟨q,hq,heq,hu⟩ := send_edge i hi j hj hn
  obtain ⟨_,_,_,_,_,hd,_⟩ := three_groups i hi j hj hn
  have dis : Disjoint (outgoing i ∩ S) (outgoing j ∩ S) :=
    (disjoint_iff_inter_eq_empty.mpr hd).mono inter_subset_left inter_subset_left
  unfold r at hr
  rw [← card_union_of_disjoint dis,← union_inter_distrib_right] at hr
  let W := S.image (act q)
  obtain ⟨hw,hfw,hcw⟩ := move_free hq hs hf
  have hew : edge 0 1 ∈ W := mem_image.mpr ⟨_,he,heq⟩
  have hc : (six ∩ W).card = 3 := by
    unfold W
    rw [← hu, ← image_inter _ _ (action_inj hq),card_image_of_injective _ (action_inj hq)]
    exact hr
  have hp : ∀ p ∈ forbidden 0 1 2 3, insert (edge 0 1) p ∈ blocks := by decide +kernel
  obtain ⟨u,hu',_,hb⟩ := send_three _ (mem_powersetCard.mpr ⟨inter_subset_left,hc⟩)
    (fun p hpp hsub => hfw _ (hp p hpp) (insert_subset hew (hsub.trans inter_subset_right)))
  obtain ⟨hs',hf',hc'⟩ := move_free hu' hw hfw
  refine ⟨_,hs',hf',hc'.trans hcw,?_⟩
  have hsub := image_mono (act u) (insert_subset hew
    (inter_subset_right : six ∩ W ⊆ W))
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with h | h | h
  · exact Or.inl (h ▸ hsub)
  · exact Or.inr (Or.inl (h ▸ hsub))
  · exact Or.inr (Or.inr (h ▸ hsub))

theorem five_more {B S : Points} (hb : B ∈ ({fan,fork,splitFan} : Family))
    (hs : B ⊆ S) (h9 : 9 ≤ S.card) : ∃ T ⊆ S \ B, T.card = 5 := by
  have hc : ∀ b ∈ ({fan,fork,splitFan} : Family), b.card = 4 := by decide +kernel
  apply exists_subset_card_eq
  rw [card_sdiff_of_subset hs,hc B hb]
  omega

end A401266Lean.FourLetters
