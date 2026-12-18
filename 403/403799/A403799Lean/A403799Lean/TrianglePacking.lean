import A403799Lean.ParallelClasses

/-! Residual triangle enumeration by clique search in the compatibility graph. -/
namespace A403799
open Finset

def Compatible {n : ℕ} (s t : Finset (Fin n)) : Prop := (s ∩ t).card ≤ 1
def packed {n : ℕ} (P : Finset (PairSet n)) := P.image support

theorem support_inj {n k} (c : Coloring n k) (hn : 4 ≤ n) (hc : Valid c) :
    Set.InjOn support (↑(allCherries c) : Set (PairSet n)) := by
  intro p hp q hq h
  obtain ⟨_,_,a⟩ := mem_biUnion.mp hp
  obtain ⟨_,_,b⟩ := mem_biUnion.mp hq
  have cp := center_cherry a
  have cq := center_cherry b
  exact unique_on_small hn hc (s := support p) (by rw [cp.2]; decide)
    cp.1.restrict (h.symm ▸ cq.1.restrict)

theorem extra_packing (f : Paint) (hf : Valid f) :
    (packed (extras f)).card + 5*(full f).card = (allCherries f).card ∧
    (∀ s ∈ packed (extras f), s.card = 3 ∧
      ∀ t ∈ packed (fixed f), Compatible s t) ∧
    Set.Pairwise (↑(packed (extras f)) : Set (Finset (Fin 15))) Compatible := by
  have ch : ∀ p ∈ allCherries f, Cherry f p := by
    intro p hp
    obtain ⟨_,_,a⟩ := mem_biUnion.mp hp
    exact center_cherry a
  refine ⟨?_,?_,?_⟩
  · rw [packed,card_image_iff.mpr]
    · exact extra_count f
    · intro x hx y hy eq
      exact support_inj f (by decide) hf (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 eq
  · intro s hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    obtain ⟨ap,bp⟩ := mem_sdiff.mp hp
    refine ⟨(ch p ap).2,?_⟩
    intro t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    have ne : p ≠ q := by intro eq; subst q; contradiction
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hq
    exact triangles_linear (by decide) hf (ch _ ap) (ch _ (arm_mem f h).1) ne
  · intro s hs t ht ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    exact triangles_linear (by decide) hf (ch _ (mem_sdiff.mp hp).1)
      (ch _ (mem_sdiff.mp hq).1) (fun eq => ne (congrArg support eq))

/-- Branching at any candidate either excludes it or keeps only compatible
neighbours. This holds for the dynamically chosen vertex order as well. -/
theorem split_packing {X : Type} [DecidableEq X] (R : X → X → Prop)
    [∀ a b, Decidable (R a b)] {P S : Finset X} (sub : P ⊆ S)
    (good : Set.Pairwise (↑P) R) (v : X) :
    P ⊆ S.erase v ∨ (v ∈ P ∧ P.erase v ⊆ (S.erase v).filter (R v)) := by
  by_cases h : v ∈ P
  · refine Or.inr ⟨h,?_⟩
    intro w hw
    obtain ⟨hne,hw⟩ := mem_erase.mp hw
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,sub hw⟩,good h hw hne.symm⟩
  · exact Or.inl (fun w hw => mem_erase.mpr ⟨by intro e; subst w; contradiction,sub hw⟩)

/-- A greedy proper colouring of any remaining prefix bounds every clique. -/
theorem tomita_bound {X : Type} {r : ℕ} {P S : Finset X}
    (R : X → X → Prop) (sub : P ⊆ S) (good : Set.Pairwise (↑P) R)
    (col : X → Fin r) (proper : ∀ x ∈ S, ∀ y ∈ S, R x y → col x ≠ col y) :
    P.card ≤ r := by
  have h : Set.InjOn col ↑P := by
    intro x hx y hy eq
    by_contra ne
    exact proper x (sub hx) y (sub hy) (good hx hy ne) eq
  simpa [card_image_iff.mpr h] using card_le_univ (P.image col)
end A403799
