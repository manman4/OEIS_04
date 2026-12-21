import A401266Lean.LetterArrows

/-! The empty edge set. The vertex count determines which arrow bound applies. -/

namespace A401266Lean.FourLetters
open Finset

theorem no_edges {S : Points} (hs : S ⊆ V) (hf : Free blocks S)
    (he : E ∩ S = ∅) : S.card ≤ 8 := by
  obtain ⟨q,hq,hi,hp⟩ := vertex_cover _ (mem_powerset.mpr (inter_subset_left : I ∩ S ⊆ I))
  obtain ⟨hu,hfu,hc⟩ := move_free hq hs hf
  let U := S.image (act q)
  rw [image_inter _ _ (action_inj hq),hi] at hp
  have he' : E ∩ U = ∅ := by
    have h := congrArg (Finset.image (act q)) he
    rw [image_inter _ _ (action_inj hq), move_edges q hq,image_empty] at h
    exact h
  have pick (x : ℕ) (hx : x < (I ∩ S).card) : mark U x = 1 := by
    have hx' : x ∈ I ∩ U := by rw [show I ∩ U = _ from hp]; exact mem_range.mpr hx
    exact if_pos (mem_inter.mp hx').2
  have hh := laws hfu
  have h4 : (I ∩ S).card ≤ 4 :=
    (card_le_card (inter_subset_left : I ∩ S ⊆ I)).trans point_types.1.le
  rw [← hc, size_split hu, hp,card_range,he',card_empty,card_arrows]
  rcases (show (I ∩ S).card = 0 ∨ (I ∩ S).card = 1 ∨ (I ∩ S).card = 2 ∨
      (I ∩ S).card = 3 ∨ (I ∩ S).card = 4 by omega) with h|h|h|h|h
  · have := arrows0 hh
    omega
  · have := arrows1 hh (pick 0 (by omega))
    omega
  · have := arrows2 hh (pick 0 (by omega)) (pick 1 (by omega))
    omega
  · have := arrows3 hh (pick 0 (by omega)) (pick 1 (by omega)) (pick 2 (by omega))
    omega
  · have := arrows4 hh (pick 0 (by omega)) (pick 1 (by omega)) (pick 2 (by omega)) (pick 3 (by omega))
    omega

end A401266Lean.FourLetters
