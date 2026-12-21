import A401266Lean.FourCover

/-! The nonadjacent case forces an isolated block. In its absence a degree-three deletion isolates a block. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H)
include h

theorem separate_isolated (hv : V.card = 12) (ha : alpha V H ≤ 7) (hc : H.card = 9)
    (hy : y ∈ V) (dy : degree H y = 3) (hx : x ∈ V.erase y)
    (dx : degree H x = 3) (hn : x ∉ neighbors H V y) : ∃ t, Isolated H t := by
  obtain ⟨gx,gy,ex,ey,eq⟩ := h.both_links hv ha hc hy dy hx dx hn
  apply eq
  by_contra ne
  have hs : ((V.erase y).erase x).card = 10 := by
    rw [card_erase_of_mem hx,card_erase_of_mem hy,hv]
  obtain ⟨D,hd,hk,hr,hp⟩ := gx.joint_cover gy hs ex ey ne
  have cov : Covers H D := by
    intro t ht
    rcases h.separate_rows (mem_erase.mp hx).1 hn ht with hg|⟨p,hm,rfl⟩|⟨p,hm,rfl⟩
    · exact hk _ hg
    · obtain ⟨z,hz,zd⟩ := hr _ hm
      exact ⟨z,mem_insert_of_mem hz,zd⟩
    · obtain ⟨z,hz,zd⟩ := hp _ hm
      exact ⟨z,mem_insert_of_mem hz,zd⟩
  have := h.cover_lower cov
  omega

theorem twelve_reduction (hv : V.card = 12) (ha : alpha V H ≤ 7) (hc : H.card = 9)
    (hn : ¬ ∃ t, Isolated H t) :
    ∃ x ∈ V, degree H x = 3 ∧ (restrict H (V.erase x)).card = 6 ∧
      (∀ y ∈ V.erase x, degree (restrict H (V.erase x)) y ≤ 2) ∧
      ∃ T, Isolated (restrict H (V.erase x)) T := by
  obtain ⟨cap,x,hx,hd⟩ := h.twelve_max hv ha hc
  have adj : ∀ y ∈ V.erase x, degree H y = 3 → y ∈ neighbors H V x := by
    intro y hy dy
    by_contra nn
    exact hn (h.separate_isolated hv ha hc hx hd hy dy nn)
  refine ⟨x,hx,hd,by have := h.erase_count x; omega,?_,h.twelve_adjacent hv ha hc hx hd adj⟩
  intro y hy
  have eq := h.degree_erase (mem_erase.mp hy).1
  have := cap _ (mem_erase.mp hy).2
  by_cases h3 : degree H y = 3
  · rw [if_pos (adj _ hy h3)] at eq
    omega
  omega

end System

end A401266Lean
