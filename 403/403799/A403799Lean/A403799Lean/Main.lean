import A403799Lean.RootedSearch
import A403799Lean.Verification

/-! A403799 on the interval 4..15, conditional on the explicit finite checks. -/
namespace A403799

/-- Each representative is stored after deleting the chosen root.
The matching is determined by the uncovered edges. -/
def Negative14 := ∃ R : Finset (Blocks 14),
  (∀ P M, Rooted P M → LinkTypes P M →
    ∃ Q ∈ R, ∃ p q : Equiv.Perm (Fin 14), relabel p (packed P) = relabel q Q) ∧
  ∀ P M, Rooted P M → packed P ∈ R → ¬ Survives14 P M

theorem lower14 (checked : Negative14) : ¬ Feasible 14 12 := by
  rintro ⟨f,hf⟩
  obtain ⟨R,cover,test⟩ := checked
  have h := (rooted_of_twelve hf).2.2
  obtain ⟨Q,hQ,p,q,eq⟩ := cover _ _ h (link_types h)
  let c := push (p.trans q.symm) f
  have hc : Valid c := push_valid _ f hf
  have key : packed (allCherries c) = Q := by
    unfold c
    rw [push_triangles _ f (by decide) hf,relabel_trans,eq,relabel_undo]
  exact test _ _ (rooted_of_twelve hc).2.2 (key.symm ▸ hQ) (rooted_projection hc)

structure FiniteChecks : Prop where
  tables : ∀ n, 4 ≤ n → n ≤ 15 → ∃ c : Coloring n (target n), passes c = true
  fourteen : Negative14
  fifteen : Negative15

theorem on_interval (h : FiniteChecks) (n : ℕ) (lo : 4 ≤ n) (hi : n ≤ 15) :
    a n = target n := by
  obtain ⟨c,ok⟩ := h.tables n lo hi
  by_cases small : n ≤ 13
  · exact small_exact lo small c ok
  have high : a n ≤ target n := upper c ok
  have lower : ¬ Feasible n (target n - 1) := by
    have : n = 14 ∨ n = 15 := by omega
    rcases this with rfl|rfl
    · exact lower14 h.fourteen
    · exact lower15 h.fifteen
  have : ¬ a n ≤ target n - 1 := mt le_iff.mp lower
  omega

theorem twelve_terms (h : FiniteChecks) :
    [a 4,a 5,a 6,a 7,a 8,a 9,a 10,a 11,a 12,a 13,a 14,a 15] =
      [5,5,5,7,7,8,9,10,11,12,13,14] := by
  have eq := on_interval h
  rw [eq 4 (by decide) (by decide),eq 5 (by decide) (by decide),
    eq 6 (by decide) (by decide),eq 7 (by decide) (by decide),
    eq 8 (by decide) (by decide),eq 9 (by decide) (by decide),
    eq 10 (by decide) (by decide),eq 11 (by decide) (by decide),
    eq 12 (by decide) (by decide),eq 13 (by decide) (by decide),
    eq 14 (by decide) (by decide),eq 15 (by decide) (by decide)]
  rfl
end A403799
