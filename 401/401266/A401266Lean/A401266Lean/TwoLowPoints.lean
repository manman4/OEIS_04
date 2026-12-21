import A401266Lean.SharedLabel

/-! When a fifteen-point set carries sixteen blocks, two outside rows of length
six cannot come from points lying together in an outside block. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H)
include h

theorem count_insert (hx : x ∉ T) :
    (restrict H (insert x T)).card = (restrict H T).card + (row H T x).card := by
  have he := (h.restrictTo (insert x T)).erase_count x
  have hr : row (restrict H (insert x T)) T x = row H T x := by
    ext p
    simp only [mem_row,mem_restrict]
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun h =>
      ⟨h.1,h.2.1,h.2.2,insert_subset_insert _ h.1⟩⟩
  rw [← (h.restrictTo (insert x T)).row_degree x,erase_insert hx,
    restrict_again H (subset_insert _ _),hr] at he
  exact he.symm

theorem no_extra_pair (hne : x ≠ y)
    (used : y ∈ neighbors (restrict H (V \ T)) (V \ T) x) :
    row H (insert y T) x = row H T x := by
  obtain ⟨u,hu,ux,uy⟩ := ((h.restrictTo _).neighbor_iff hne.symm).mp used
  obtain ⟨hu,su⟩ := mem_restrict.mp hu
  ext p
  rw [mem_row,mem_row]
  refine ⟨?_,fun hp => ⟨hp.1.trans (subset_insert _ _),hp.2⟩⟩
  rintro ⟨hp,hc,ht⟩
  have ny : y ∉ p := by
    intro hm
    have eq := linear_iff_unique_pair.mp h.linear {x,y} (card_eq_two.mpr ⟨_,_,hne,rfl⟩)
      _ ht _ hu (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hm)))
      (insert_subset ux (singleton_subset_iff.mpr uy))
    have sub : p ⊆ {y} := by
      intro a ha
      have hw : a ∈ u := eq ▸ (show a ∈ insert x p from mem_insert_of_mem ha)
      exact mem_singleton.mpr ((mem_insert.mp (hp ha)).resolve_right (mem_sdiff.mp (su hw)).2)
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  exact ⟨fun z hz => (mem_insert.mp (hp hz)).resolve_left (fun e => ny (e ▸ hz)),hc,ht⟩

theorem low_apart (hb : Min17 V H) (hs : T ⊆ V) (ht : T.card = 15)
    (hc : (restrict H T).card = 16) (hx : x ∈ V \ T) (hy : y ∈ V \ T) (hne : x ≠ y)
    (dx : (row H T x).card = 6) (dy : (row H T y).card = 6) :
    y ∈ missingPartners (V \ T) (restrict H (V \ T)) x := by
  refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne.symm,hy⟩,?_⟩
  intro used
  obtain ⟨hyv,ny⟩ := mem_sdiff.mp hy
  have su := insert_subset hyv hs
  have sz : (insert y T).card = 16 := by rw [card_insert_of_notMem ny,ht]
  have he := h.count_insert ny
  rw [hc,dy] at he
  have hx' : x ∈ V \ insert y T := mem_sdiff.mpr
    ⟨(mem_sdiff.mp hx).1,by simp [hne,(mem_sdiff.mp hx).2]⟩
  have hh := h.sharp_extension hb su sz hx' (by omega)
  rw [h.no_extra_pair hne used,dx] at hh
  omega

end System

end A401266Lean
