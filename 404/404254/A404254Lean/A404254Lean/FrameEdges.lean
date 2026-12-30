import A404254Lean.FrameMap

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
namespace Frame
variable (r : G.Frame s p q a b)
include r

theorem liftBow (h : bow i j = true) (d : j ≠ 11) :
    G.adj (icoLabels p q a b i) (icoLabels p q a b j) := by
  simp only [bow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have low (t : ℕ) (u' : t < 5) : icoLabels p q a b t = a t := if_pos u'
  have high (t : ℕ) (l : 5 ≤ t) (m : t < 10) : icoLabels p q a b t = b ((t+2)%5) := by
    simp [icoLabels,not_lt.mpr l,m]
  rcases h with ⟨l,e⟩|⟨⟨l,m⟩,e⟩
  · rw [low i l]
    rcases e with ((rfl|rfl)|rfl)|rfl
    · rw [low _ (by omega)]
      exact r.ring.ringStep (by omega)
    · rw [high _ (by omega) (by omega)]
      have q' : step5 ((5+(i+2)%5+2)%5) = i := by unfold step5; omega
      have edge := (r.outer (i := (5+(i+2)%5+2)%5) (by omega)).2.2.1
      rw [q'] at edge
      exact edge
    · rw [high _ (by omega) (by omega),show (5+(i+3)%5+2)%5 = i by omega]
      exact (r.outer (by omega)).2.1
    · change G.adj (a i) p
      exact G.symm (r.inner (by omega)).2
  have eq := e.resolve_right d
  subst j
  rw [high _ l m,high _ (by omega) (by omega),
    show (5+(i+1)%5+2)%5 = step5 ((i+2)%5) by unfold step5; omega]
  exact r.outerStep (by omega)

theorem beforePole (hi : i ≠ 11) (hj : j ≠ 11) (h : I.adj i j) :
    G.adj (icoLabels p q a b i) (icoLabels p q a b j) := by
  have t := (Bool.and_eq_true _ _).mp (show ico i j = true from h)
  exact ((Bool.or_eq_true _ _).mp t.2).elim (fun e => r.liftBow e hj)
    (fun e => G.symm (r.liftBow e hi))

theorem imageRing (m : i ∈ base)
    (h : ∀ j ∈ base, I.adj i j → G.adj (icoLabels p q a b i) (icoLabels p q a b j)) :
    (I.nbr base i).image (icoLabels p q a b) = G.nbr s (icoLabels p q a b i) := by
  apply eq_of_subset_of_card_le
  · apply image_subset_iff.mpr
    intro j n
    obtain ⟨l,e⟩ := mem_filter.mp n
    exact mem_filter.mpr ⟨r.labelMem l,h _ l e⟩
  rw [card_image_of_injOn (r.labelInj.mono (show ↑(I.nbr base i) ⊆ (↑base : Set ℕ)
    from fun t h' => show t ∈ base from (I.nbr_subset base i) h')),regular_ico i m,r.g.regFive (r.labelMem m)]

end Frame
end A404254Lean.Graph
