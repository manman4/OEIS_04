import A403799Lean.RootedSearch
import A403799Lean.SearchEnd
import A403799Lean.Orbits

/-! A403799 on the interval 4..15, conditional on the explicit finite checks. -/
namespace A403799

open Finset

/-- Blocks through the new point are encoded by their two old
points. The last two clauses cover root pairs and old pairs. -/
def Completed (T : Blocks 14) (M : PairSet 14) :=
  (∀ s ∈ T, s.card = 3) ∧ (∀ e ∈ M, e.card = 2) ∧
  (∀ v : Fin 14, ∃! e, e ∈ M ∧ v ∈ e) ∧
  ∀ e ∈ edges (univ : Finset (Fin 14)), ∃! s, s ∈ T ∪ M ∧ e ⊆ s

theorem completion {P M} (h : Rooted P M) : Completed (packed P) M := by
  have two : ∀ e ∈ M, e.card = 2 := by
    intro e he
    rw [h.2.2.1] at he
    exact (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  refine ⟨?_,two,?_,?_⟩
  · intro s hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    exact h.1 p hp
  · intro v
    obtain ⟨e,he⟩ := card_eq_one.mp (h.2.2.2 v)
    refine ⟨e,mem_filter.mp (show e ∈ M.filter (v ∈ ·) by rw [he]; simp),?_⟩
    intro a ha
    have hit : a ∈ M.filter (v ∈ ·) := mem_filter.mpr ha
    rwa [he,mem_singleton] at hit
  · intro e he
    have sz := (mem_powersetCard.mp he).2
    have sub : ∀ s ∈ M, e ⊆ s → s = e := by
      intro s hs le
      exact (eq_of_subset_of_card_le le (by rw [two s hs,sz])).symm
    by_cases hit : e ∈ P.biUnion triEdges
    · obtain ⟨p,hp,ep⟩ := mem_biUnion.mp hit
      refine ⟨support p,⟨mem_union_left _ (mem_image_of_mem support hp),
        (mem_powersetCard.mp ep).1⟩,?_⟩
      rintro s ⟨hs,le⟩
      rcases mem_union.mp hs with t|a
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp t
        by_cases eq : p = q
        · rw [eq]
        exact (disjoint_left.mp (h.2.1 hp hq eq) ep (mem_powersetCard.mpr ⟨le,sz⟩)).elim
      · rw [sub s a le,h.2.2.1] at a
        exact ((mem_sdiff.mp a).2 hit).elim
    · have em : e ∈ M := by rw [h.2.2.1]; exact mem_sdiff.mpr ⟨he,hit⟩
      refine ⟨e,⟨mem_union_right _ em,Subset.rfl⟩,?_⟩
      rintro s ⟨hs,le⟩
      rcases mem_union.mp hs with t|a
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp t
        exact (hit (mem_biUnion.mpr ⟨p,hp,mem_powersetCard.mpr ⟨le,sz⟩⟩)).elim
      exact sub _ a le

/-- Each representative is stored after deleting the chosen root.
The matching is determined by the uncovered edges. -/
def Negative14 := ∃ R : Finset (Blocks 14),
  (∀ P M, Completed (packed P) M → LinkTypes P M →
    ∃ Q ∈ R, ∃ p q : Equiv.Perm (Fin 14), relabel p (packed P) = relabel q Q) ∧
  ∀ P M, Rooted P M → packed P ∈ R → ¬ Survives14 P M

theorem lower14 (checked : Negative14) : ¬ Feasible 14 12 := by
  rintro ⟨f,hf⟩
  obtain ⟨R,cover,test⟩ := checked
  have h := (rooted_of_twelve hf).2.2
  obtain ⟨Q,hQ,p,q,eq⟩ := cover _ _ (completion h) (link_types h)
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
