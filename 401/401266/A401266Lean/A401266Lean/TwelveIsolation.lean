import A401266Lean.LiftIsolation

/-! The isolation lemma and its consequences without any isolation hypothesis. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

theorem twelve_isolation : TwelveIsolation := by
  intro V H h hv ha hc
  by_contra hn
  obtain ⟨x,hx,hd,hs,cap,D,hi⟩ := h.twelve_reduction hv ha hc hn
  exact hn ⟨D,h.lift_isolation hv ha hx hd hs cap hi⟩

namespace System
variable (h : System V H)
include h

theorem thirteen_lower (hv : V.card = 13) (ha : alpha V H ≤ 7) : 13 ≤ H.card :=
  h.thirteen_count twelve_isolation hv ha

theorem thirteen_regular_or_isolated (hv : V.card = 13)
    (ha : alpha V H ≤ 7) (hc : H.card = 13) :
    (∀ x ∈ V, degree H x = 3) ∨ ∃ T, Isolated H T :=
  h.thirteen_equality twelve_isolation hv ha hc

theorem eleven_isolated_six (hv : V.card = 11) (ha : alpha V H ≤ 6) (hc : H.card = 9) :
    ∃ T, Isolated H T ∧ (V \ T).card = 8 ∧ (restrict H (V \ T)).card = 8 :=
  h.eleven_equality_six twelve_isolation hv ha hc

end System

end A401266Lean
