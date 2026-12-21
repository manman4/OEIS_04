import A401266Lean.IncidenceIso

/-! A permutation may match two ground sets while mapping a distinguished subset
to another of the same size. This includes the isolated points of a seed. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {W : Points}

theorem permute_part (ht : T ⊆ V) (hu : U ⊆ W)
    (hv : V.card = W.card) (hc : T.card = U.card) :
    ∃ e : Equiv.Perm ℕ, V.image e = W ∧ T.image e = U := by
  induction V using Finset.induction_on generalizing T U W with
  | empty =>
    have hw : W = ∅ := card_eq_zero.mp hv.symm
    subst W
    simp only [subset_empty] at ht hu
    exact ⟨Equiv.refl _,by simp,by simp [ht,hu]⟩
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx] at hv
    have hy : ∃ y ∈ W, (x ∈ T ↔ y ∈ U) := by
      by_cases hxt : x ∈ T
      · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < U.card by rw [← hc]; exact card_pos.mpr ⟨x,hxt⟩)
        exact ⟨y,hu hy,iff_of_true hxt hy⟩
      · have hsub : T ⊆ S := by
          intro z hz
          exact (mem_insert.mp (ht hz)).resolve_left (by rintro rfl; exact hxt hz)
        have := card_le_card hsub
        obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (W \ U).card by rw [card_sdiff_of_subset hu]; omega)
        exact ⟨y,(mem_sdiff.mp hy).1,iff_of_false hxt (mem_sdiff.mp hy).2⟩
    obtain ⟨y,hy,hm⟩ := hy
    have sub : T.erase x ⊆ S := fun z hz =>
      (mem_insert.mp (ht (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
    have size : (T.erase x).card = (U.erase y).card := by
      by_cases hxt : x ∈ T
      · rw [card_erase_of_mem hxt,card_erase_of_mem (hm.mp hxt),hc]
      rw [erase_eq_of_notMem hxt,erase_eq_of_notMem (mt hm.mpr hxt),hc]
    obtain ⟨e,he,hp⟩ := ih sub (erase_subset_erase y hu) (by rw [card_erase_of_mem hy]; omega) size
    let f := e.trans (Equiv.swap (e x) y)
    have fx : f x = y := Equiv.swap_apply_left _ _
    have eq (z) (hz : z ∈ S) : f z = e z := by
      have h1 : z ≠ x := fun es => hx (es ▸ hz)
      have h2 : e z ∈ W.erase y := he ▸ mem_image_of_mem e hz
      exact Equiv.swap_apply_of_ne_of_ne (fun ee => h1 (e.injective ee)) (mem_erase.mp h2).1
    have hg : (T.erase x).image f = U.erase y :=
      (image_congr (fun z hz => eq z (sub hz))).trans hp
    refine ⟨f,?_,?_⟩
    · rw [image_insert,fx,image_congr eq,he,insert_erase hy]
    · by_cases hxt : x ∈ T
      · calc
          T.image f = (insert x (T.erase x)).image f := by rw [insert_erase hxt]
          _ = U := by rw [image_insert,fx,hg,insert_erase (hm.mp hxt)]
      rwa [erase_eq_of_notMem hxt,erase_eq_of_notMem (mt hm.mpr hxt)] at hg

theorem System.seed_types (h : System V H) (hv : V.card = 8) (hc : H.card ≤ 1) :
    Iso V H (range 8) ∅ ∨ Iso V H (range 8) {range 3} := by
  by_cases he : H = ∅
  · obtain ⟨e,he',_⟩ := permute_part (empty_subset V) (empty_subset (range 8))
      (by rw [card_range,hv]) rfl
    exact Or.inl ⟨e,he',by simp [rename,he]⟩
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  obtain ⟨p,hp⟩ := card_eq_one.mp (show H.card = 1 by omega)
  have hm : p ∈ H := by rw [hp]; simp
  obtain ⟨e,he',hg⟩ := permute_part (h.inside _ hm) (show range 3 ⊆ range 8 by decide)
    (by rw [card_range,hv]) (by rw [h.triple _ hm,card_range])
  exact Or.inr ⟨e,he',by simp [rename,hp,hg]⟩

end A401266Lean
