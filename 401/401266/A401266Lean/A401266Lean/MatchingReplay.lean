import A401266Lean.CoreCover

/-! A matching can be reconstructed by branching at an arbitrary first free point. If its support is the whole set, no skip branch is used. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace SideLayers

inductive Trace (pick : Points → ℕ) (perfect : Bool) (E : Family) : Points → ℕ → Family → Prop
  | stop {W : Points} {n : ℕ} (done : W = ∅ ∨ n = 0) (full : perfect = true → W = ∅) :
      Trace pick perfect E W n ∅
  | skip {W : Points} {n : ℕ} {M : Family} (allow : perfect = false)
      (hx : pick W ∈ W) (pos : 0 < n) (next : Trace pick perfect E (W.erase (pick W)) n M) :
      Trace pick perfect E W n M
  | pair {W : Points} {n y : ℕ} {M : Family} (hx : pick W ∈ W) (pos : 0 < n)
      (hy : y ∈ W.erase (pick W)) (edge : ({pick W,y} : Points) ∈ E)
      (next : Trace pick perfect E ((W.erase (pick W)).erase y) (n-1) M) :
      Trace pick perfect E W n (insert {pick W,y} M)

theorem reconstruct {pick : Points → ℕ} (choice : ∀ W : Points, W.Nonempty → pick W ∈ W)
    {perfect : Bool} {M E : Family} {n : ℕ} (m : PairsOn V M) (sub : M ⊆ E)
    (room : M.card ≤ n) (all : perfect = true → M.biUnion id = V) :
    Trace pick perfect E V n M := by
  induction V using Finset.strongInductionOn generalizing M n with
  | _ V ih =>
    have test := visit m sub room
    by_cases done : V = ∅ ∨ n = 0
    · have em := test.1 done
      subst M
      exact .stop done (fun e => by simpa using (all e).symm)
    have hx := choice V (nonempty_iff_ne_empty.mpr (fun e => done (Or.inl e)))
    have pos := Nat.pos_of_ne_zero (fun e => done (Or.inr e))
    rcases test.2 _ hx pos with ⟨away,rem⟩|⟨y,hy,edge,hp,rem,le,se,eq⟩
    · have no : perfect ≠ true := fun e => away ((all e).symm ▸ hx)
      exact .skip (by cases perfect <;> simp_all only [not_true_eq_false])
        hx pos (ih _ (erase_ssubset hx) rem sub room (fun e => (no e).elim))
    · have full (e : perfect = true) :
          (M.erase {pick V,y}).biUnion id = (V.erase (pick V)).erase y := by
        apply eq_of_subset_of_card_le rem.union_sub
        have sz := m.union_card
        rw [all e] at sz
        rw [rem.union_card,card_erase_of_mem hp,card_erase_of_mem hy,card_erase_of_mem hx]
        omega
      have next := ih _ (ssubset_trans (erase_ssubset hy) (erase_ssubset hx)) rem se le full
      exact eq ▸ Trace.pair hx pos hy edge next

end SideLayers

end A401266Lean
