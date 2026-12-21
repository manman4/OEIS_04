import A401266Lean.CompletionDegree

/-! A point of degree two is unique if present. In that case every row of size seven misses a point of degree at least four. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (hs : T ⊆ V) (ht : T.card = 15) (hq : ¬ deficient23 V H ⊆ T)
    (hb : (restrict H T).card ≤ 16)
include h hv hc hs ht hq hb

theorem degree_filter :
    let d := degree (restrict H T)
    (∀ x ∈ T, 2 ≤ d x) ∧
    ∀ x ∈ T, d x = 2 →
      (row H (V \ T) x).card = 0 ∧ (∀ y ∈ T, d y = 2 → x = y) ∧
      ∀ s ∈ V \ T, (row H T s).card = 7 → ∀ z ∈ omitted H T s, 4 ≤ d z := by
  have eq := fun a ha => h.completion_degree hv hc hs ht hq hb (x := a) ha
  dsimp only at eq ⊢
  constructor
  · intro x hx
    have := eq x hx
    omega
  intro x hx dx
  obtain ⟨px,_,_,out,uniq⟩ := (eq x hx).resolve_left (by omega)
  refine ⟨by omega,?_,?_⟩
  · intro y hy dy
    exact uniq y hy ((eq y hy).resolve_left (by omega)).2.1
  intro s hs' size z hz
  obtain ⟨_,_,m,all,_⟩ := h.split_rows hv hc hs ht hq hb
  obtain ⟨a,_,_,ha⟩ := m.partner all hs'
  obtain ⟨b,hb',hp⟩ := h.leave_tag ha (card_eq_zero.mp out)
  rw [h.shared_label sdiff_disjoint ht hb' hp (mem_insert_self _ _) size,mem_singleton] at hz
  subst z
  have pos := card_pos.mpr (show (row H (V \ T) b).Nonempty from ⟨_,hp⟩)
  rcases eq b hb' with hh|hh
  · omega
  · have := uniq b hb' hh.2.1
    subst b
    omega

end System

end A401266Lean
