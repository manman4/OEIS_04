import A401266Lean.FiveTransfer

/-! If the three disjoint pairs touch an isolated block, failure of every cover would give a square or a triangle. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace Five

structure Obstruction (W D : Points) (R : Family) (l : ℕ → Points) : Prop where
  size : R.card = 3
  pair : ∀ p ∈ R, p.card = 2
  sep : (R : Set Points).PairwiseDisjoint id
  one : ∀ p ∈ R, ∃ z ∈ p, z ∈ W
  two : ∀ p ∈ R, ¬ (p ∩ D).Nonempty → p ⊆ W
  code : ∀ z ∈ W, l z ∈ codes
  inj : Set.InjOn l W
  forced : ∀ p ∈ R, ∀ q ∈ R, ∀ r ∈ R, p ≠ q → p ≠ r → q ≠ r → (r ∩ D).Nonempty →
    ∀ a ∈ p, a ∈ W → ∀ b ∈ q, b ∈ W → bad (l a) (l b)

namespace Obstruction
variable {W D p q r : Points} {R : Family} {l : ℕ → Points} (g : Obstruction W D R l)
include g

theorem square (hp : p ∈ R) (hq : q ∈ R) (hr : r ∈ R)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (dr : (r ∩ D).Nonempty) (dp : ¬ (p ∩ D).Nonempty) : False := by
  obtain ⟨a,b,ab,ep⟩ := card_eq_two.mp (g.pair p hp)
  have ap : a ∈ p := by rw [ep]; simp
  have bp : b ∈ p := by rw [ep]; simp
  have aw := g.two p hp dp ap
  have bw := g.two p hp dp bp
  have unique (c : ℕ) (cw : c ∈ W) (ac : bad (l a) (l c)) (bc : bad (l b) (l c))
      (d : ℕ) (dw : d ∈ W) (ad : bad (l a) (l d)) (bd : bad (l b) (l d)) : c = d :=
    g.inj cw dw (no_square _ (g.code _ aw) _ (g.code _ bw)
      (fun e => ab (g.inj aw bw e)) _ (g.code _ cw) ac bc _ (g.code _ dw) ad bd)
  have f := g.forced p hp q hq r hr pq pr qr dr
  by_cases dq : (q ∩ D).Nonempty
  · obtain ⟨c,cq,cw⟩ := g.one _ hq
    obtain ⟨d,dd,dw⟩ := g.one _ hr
    have k := g.forced p hp r hr q hq pr pq qr.symm dq
    have eq := unique c cw (f a ap aw c cq cw) (f b bp bw c cq cw)
      d dw (k a ap aw d dd dw) (k b bp bw d dd dw)
    exact disjoint_left.mp (g.sep hq hr qr) cq (eq.symm ▸ dd)
  obtain ⟨c,d,cd,eq⟩ := card_eq_two.mp (g.pair q hq)
  have cq : c ∈ q := by rw [eq]; simp
  have dq' : d ∈ q := by rw [eq]; simp
  have cw := g.two _ hq dq cq
  have dw := g.two _ hq dq dq'
  exact cd (unique c cw (f a ap aw c cq cw) (f b bp bw c cq cw)
    d dw (f a ap aw d dq' dw) (f b bp bw d dq' dw))

theorem avoids (hr : r ∈ R) : ¬ (r ∩ D).Nonempty := by
  intro dr
  obtain ⟨p,q,pq,e⟩ := card_eq_two.mp (show (R.erase r).card = 2 by
    rw [card_erase_of_mem hr,g.size])
  obtain ⟨pr,hp⟩ := mem_erase.mp (show p ∈ R.erase r by rw [e]; simp)
  obtain ⟨qr,hq⟩ := mem_erase.mp (show q ∈ R.erase r by rw [e]; simp)
  have dp : (p ∩ D).Nonempty := by
    by_contra hn
    exact g.square hp hq hr pq pr qr dr hn
  have dq : (q ∩ D).Nonempty := by
    by_contra hn
    exact g.square hq hp hr pq.symm qr pr dr hn
  obtain ⟨a,ap,aw⟩ := g.one _ hp
  obtain ⟨b,bq,bw⟩ := g.one _ hq
  obtain ⟨c,cr,cw⟩ := g.one _ hr
  exact no_triangle _ (g.code _ aw) _ (g.code _ bw)
    (g.forced p hp q hq r hr pq pr qr dr a ap aw b bq bw) _ (g.code _ cw)
    (g.forced p hp r hr q hq pr pq qr.symm dq a ap aw c cr cw)
    (g.forced q hq r hr p hp qr pq.symm pr.symm dp b bq bw c cr cw)

end Obstruction
end Five

end A401266Lean
