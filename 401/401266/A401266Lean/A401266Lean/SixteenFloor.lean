import A401266Lean.PairPartition

/-! If a 16-point restriction has only 21 blocks, all seven rows are perfect.
A unique globally unused internal pair then contradicts even unused degree. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H) (hv : V.card = 23)
include h hv

theorem no_single_hole (hs : T ⊆ V) (closed : ∀ x ∈ T, ∀ y ∈ V \ T, y ∈ neighbors H V x) :
    (unused H T).card ≠ 1 := by
  intro hc
  obtain ⟨p,hp⟩ := card_eq_one.mp hc
  have hu : p ∈ unused H T := by rw [hp]; simp
  obtain ⟨he,hn⟩ := mem_filter.mp hu
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp he
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp hc
  have hx := ht (mem_insert_self _ _)
  have eq : V.erase x \ neighbors H V x = {y} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hm,hno⟩ := mem_sdiff.mp hz
      have ht' : z ∈ T := by
        by_contra nz
        exact hno (closed x hx z (mem_sdiff.mpr ⟨(mem_erase.mp hm).2,nz⟩))
      obtain ⟨h2,hn⟩ := mem_filter.mp ((h.unused_iff (hs hx)).mp hz)
      have hz' : ({x,z} : Points) ∈ unused H T := mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hx (singleton_subset_iff.mpr ht'),(mem_powersetCard.mp h2).2⟩,hn⟩
      rw [hp,mem_singleton] at hz'
      have hm : y ∈ ({x,z} : Points) := by rw [hz']; simp
      exact mem_singleton.mpr (mem_singleton.mp ((mem_insert.mp hm).resolve_left ne.symm)).symm
    · intro hz
      rw [mem_singleton] at hz
      subst z
      exact (h.unused_iff (hs hx)).mpr
        (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht.trans hs,hc⟩,hn⟩)
  have hh := h.even_unused hv (hs hx)
  rw [eq,card_singleton] at hh
  contradiction

theorem min16 (hb : Min17 V H) (hs : T ⊆ V) (ht : T.card = 16) :
    22 ≤ (restrict H T).card := by
  by_contra! lo
  obtain ⟨hc,hm⟩ := h.perfect16 hv hb hs ht (by omega)
  have closed : ∀ x ∈ T, ∀ y ∈ V \ T, y ∈ neighbors H V x := by
    intro x hx y hy
    have hn := (mem_sdiff.mp hy).2
    have g := h.row_pairs hn
    have eq := eq_of_subset_of_card_le g.union_sub (by rw [g.union_card,hm y hy,ht])
    obtain ⟨p,hp,hx'⟩ := mem_biUnion.mp (show x ∈ (row H T y).biUnion id by rwa [eq])
    exact (h.neighbor_iff (by rintro rfl; exact hn hx : y ≠ x)).mpr
      ⟨_,(mem_row.mp hp).2.2,mem_insert_of_mem hx',mem_insert_self _ _⟩
  have he := h.pair_partition T
  rw [sum_const_nat hm,card_sdiff_of_subset hs,hv,hc,ht,show Nat.choose 16 2 = 120 by decide] at he
  exact h.no_single_hole hv hs closed (by omega)

end System

end A401266Lean
