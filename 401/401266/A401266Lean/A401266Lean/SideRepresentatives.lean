import A401266Lean.SideVisit
import A401266Lean.Replay

/-! The local caps filter the final sides, not the intermediate ten-point layer used to generate eleven points. Relabelings are independent on the two sides. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace SideLayers

def Local (V : Points) (H : Family) : Prop :=
  (∀ T ⊆ V, T.card = 7 ∨ T.card = 8 →
    (restrict H T).card + (if V.card = 10 then 2 else 1) ≤ T.card) ∧
  (V.card = 10 → ∀ T ⊆ V, T.card = 6 → (restrict H T).card ≤ 3)

theorem local_image (h : Local V H) (e : Equiv.Perm ℕ) : Local (V.image e) (rename e H) := by
  have move (T : Points) (ht : T ⊆ V.image e) :
      ∃ S ⊆ V, S.card = T.card ∧ (restrict H S).card = (restrict (rename e H) T).card := by
    let S := T.image e.symm
    have eq : S.image e = T := by simp [S,image_image,Function.comp_def]
    have sub := (image_subset_image_iff e.injective).mp (eq.symm ▸ ht : S.image e ⊆ V.image e)
    refine ⟨S,sub,card_image_of_injective _ e.symm.injective,?_⟩
    rw [← eq]
    unfold restrict rename
    rw [filter_image,card_image_of_injective _ (image_injective e.injective)]
    simp only [image_subset_image_iff e.injective]
  unfold Local
  rw [card_image_of_injective _ e.injective]
  constructor
  · intro T ht sz
    obtain ⟨S,sub,cs,es⟩ := move T ht
    rw [← cs,← es]
    exact h.1 _ sub (by rwa [cs])
  · intro ten T ht sz
    obtain ⟨S,sub,cs,es⟩ := move T ht
    rw [← es]
    exact h.2 ten S sub (cs.trans sz)

theorem replay {J : Family} (h : System V H) (ha : alpha V H ≤ 6) (hx : x ∈ V)
    (hc : H.card ≤ cap V.card) (hi : Iso (V.erase x) (restrict H (V.erase x)) T J)
    (hy : y ∉ T) (prev : Built T J) :
    ∃ M, Built (insert y T) (restore J M y) ∧ Iso V H (insert y T) (restore J M y) := by
  obtain ⟨e,ey,ew,ej⟩ := hi.fresh (h.restrictTo _) (notMem_erase _ _) hy
  have ev : V.image e = insert y T := by rw [← ew,← ey,← image_insert,insert_erase hx]
  have g := h.renameBy e.injective
  have hn : y ∈ V.image e := ev.symm ▸ mem_insert_self _ _
  have hw : (V.image e).erase y = T := by rw [ev,erase_insert hy]
  have er : restrict (rename e H) ((V.image e).erase y) = J := by
    rw [hw,← ew,← ej]
    unfold restrict rename
    rw [filter_image]
    simp only [image_subset_image_iff e.injective]
  have hr := g.recover y
  have fe := g.link_feasible (by rwa [alpha_rename e.injective] : alpha _ _ ≤ 6)
    (erase_subset y _) (mem_sdiff.mpr ⟨hn,notMem_erase _ _⟩)
  have sz : T.card + 1 = V.card := by
    rw [← hw,card_erase_of_mem hn,Nat.sub_add_cancel (card_pos.mpr ⟨_,hn⟩),
      card_image_of_injective _ e.injective]
  have count := g.erase_count y
  rw [← g.row_degree,er,hw,rename,card_image_of_injective _ (image_injective e.injective)] at count
  rw [er,hw] at hr fe
  exact ⟨_,.add prev hy (by rw [sz]; exact count.le.trans hc) fe,⟨e,ev,hr.symm⟩⟩

end SideLayers

end A401266Lean
