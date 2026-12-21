import A401266Lean.LayerSearch

/-! Every labelled system in the bounded layers is obtainable before quotienting
by isomorphism. The second test uses only the 20 to 22 block part of layer 16. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace Layers
open RowSearch

theorem generate (b : Policy) (h : System V H) (ha : alpha V H ≤ 8)
    (lo : 8 ≤ V.card) (hi : V.card ≤ 17) (hc : H.card ≤ cap V.card) :
    Built b V H := by
  induction n : V.card using Nat.strong_induction_on generalizing V H with
  | h n ih =>
    by_cases he : V.card = 8
    · rw [he] at hc
      have one : H.card ≤ 1 := hc
      by_cases em : H = ∅
      · rw [em]; exact Built.empty he
      have ch : H.card = 1 := le_antisymm one (card_pos.mpr (nonempty_iff_ne_empty.mpr em))
      obtain ⟨p,hp⟩ := card_eq_one.mp ch
      have hm : p ∈ H := by rw [hp]; simp
      rw [hp]
      exact Built.single he (h.inside _ hm) (h.triple _ hm)
    obtain ⟨x,hx,hm⟩ := exists_max_image V (degree H) (card_pos.mp (by omega))
    have hc' := h.delete_max hc hx hm
    rw [← cap_step (by omega) hi] at hc'
    have es := card_erase_of_mem hx
    have prev := ih (V.card-1) (by omega) (h.restrictTo (V.erase x))
      ((alpha_restrict_le (erase_subset _ _)).trans ha) (by omega) (by omega) (by rwa [es]) es
    obtain ⟨room,trial⟩ := eligible h hx ha hm b
    have eq : (V.erase x).card + 1 = V.card := by omega
    have res := Built.add prev (notMem_erase x V)
      (fun y hy => ((h.max_degree_iff x).mp hm y hy).1)
      (by rw [eq,h.erase_count]; exact hc) room trial
    rwa [insert_erase hx,h.recover] at res

theorem shared_layer (b : Policy) (h : System V H) (hv : V.card = 17)
    (ha : alpha V H ≤ 8) (hc : H.card = 28) (hx : x ∈ V) (hd : 6 ≤ degree H x) :
    let S := V.erase x
    let B := restrict H S
    S.card = 16 ∧ 20 ≤ B.card ∧ B.card ≤ 22 ∧ Built b S B ∧
      Emits b true (unused B S) (targets S B 8) (28 - B.card) (row H S x) := by
  have he : (V.erase x).card = 16 := by rw [card_erase_of_mem hx,hv]
  have hu := h.degree_bound hx
  have ec := h.erase_count x
  have hb : (restrict H (V.erase x)).card ≤ 22 := by omega
  refine ⟨he,by omega,hb,generate b (h.restrictTo _) ((alpha_restrict_le
    (erase_subset _ _)).trans ha) (by omega) (by omega) (by rw [he]; exact hb),?_⟩
  have hg : 28 - (restrict H (V.erase x)).card = degree H x := by omega
  rw [hg]
  exact h.link_emitted ha hx b

end Layers

end A401266Lean
