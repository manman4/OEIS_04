import A401266Lean.SeedTypes

/-! Transport one extension to any representative of its deletion, with the
new point mapped to an arbitrary fresh label. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {W : Points} {J : Family}

theorem Iso.fresh (h : System V H) (hi : Iso V H W J) (hx : x ∉ V) (hy : y ∉ W) :
    ∃ e : Equiv.Perm ℕ, e x = y ∧ V.image e = W ∧ rename e H = J := by
  obtain ⟨g,hg,hj⟩ := hi
  let e := g.trans (Equiv.swap (g x) y)
  have eq (a : ℕ) (ha : a ∈ V) : e a = g a := by
    have ma : g a ∈ W := hg ▸ mem_image_of_mem g ha
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => hx (g.injective h ▸ ha)) (fun h => hy (h ▸ ma))
  refine ⟨e,Equiv.swap_apply_left _ _,(image_congr eq).trans hg,?_⟩
  exact Eq.trans (image_congr fun t ht => image_congr fun a ha => eq a (h.inside t ht ha)) hj

theorem rename_degree (e : Equiv.Perm ℕ) (H : Family) (x : ℕ) :
    degree (rename e H) (e x) = degree H x := by
  unfold degree rename
  rw [filter_image,card_image_of_injective _ (image_injective e.injective)]
  simp [e.injective.eq_iff]

theorem System.replay (h : System V H) (hx : x ∈ V) (ha : alpha V H ≤ 8)
    (hm : ∀ z ∈ V, degree H z ≤ degree H x)
    (hi : Iso (V.erase x) (restrict H (V.erase x)) W J)
    (hy : y ∉ W) (b : RowSearch.Policy) :
    ∃ M : Family, Iso V H (insert y W) (restore J M y) ∧
      (∀ z ∈ W, degree J z ≤ degree H x) ∧
      2 * degree H x ≤ (Layers.mask W J (degree H x)).card ∧
      RowSearch.Emits b true (Layers.pool W J (degree H x)) (targets W J 8) (degree H x) M := by
  obtain ⟨e,ey,ew,ej⟩ := hi.fresh (h.restrictTo _) (notMem_erase _ _) hy
  have ev : V.image e = insert y W := by
    rw [← ew,← ey,← image_insert,insert_erase hx]
  have g := h.renameBy e.injective
  have hn : y ∈ V.image e := ev.symm ▸ mem_insert_self _ _
  have hd : degree (rename e H) y = degree H x := by rw [← ey,rename_degree]
  have hw : (V.image e).erase y = W := by rw [ev,erase_insert hy]
  have er : restrict (rename e H) ((V.image e).erase y) = J := by
    rw [hw,← ew,← ej]
    unfold restrict rename
    rw [filter_image]
    simp only [image_subset_image_iff e.injective]
  have hm' : ∀ z ∈ V.image e, degree (rename e H) z ≤ degree (rename e H) y := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    rw [hd,rename_degree]
    exact hm _ ha
  have he := Layers.eligible g hn (by rwa [alpha_rename e.injective]) hm' b
  have low := (g.max_degree_iff y).mp hm'
  have hr := g.recover y
  dsimp only at he
  rw [er,hw,hd] at he low
  rw [er,hw] at hr
  exact ⟨_,⟨e,ev,hr.symm⟩,fun z hz => (low z hz).1,he⟩

end A401266Lean
