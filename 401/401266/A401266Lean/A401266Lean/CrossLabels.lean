import A401266Lean.RowCount

/-! A label z of a pair p in T is characterized by p belonging to the row of z on T.
The label cannot occur on a row edge at either endpoint, nor on a second pair meeting p. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable {p q : Points} {z : ℕ}

theorem labels_distinct (h : System V H) (hz : z ∉ T)
    (hp : p ∈ row H T z) (hq : q ∈ row H T z) (hne : p ≠ q)
    (hx : x ∈ p) (hy : x ∈ q) : False :=
  disjoint_left.mp (h.row_matching hz hp hq hne) hx hy

theorem label_not_endpoint (h : System V H) (hd : Disjoint T U) (hz : z ∈ U)
    (hp : p ∈ row H T z) (hx : x ∈ p) (hq : q ∈ row H U x) : z ∉ q := by
  intro hqz
  obtain ⟨hs,hc,ht⟩ := mem_row.mp hp
  obtain ⟨hu,_,hv⟩ := mem_row.mp hq
  have ne : x ≠ z := by rintro rfl; exact disjoint_left.mp hd (hs hx) hz
  have he := linear_iff_unique_pair.mp h.linear {x,z}
    (card_eq_two.mpr ⟨_,_,ne,rfl⟩) _ ht _ hv
    (insert_subset (mem_insert_of_mem hx) (singleton_subset_iff.mpr (mem_insert_self _ _)))
    (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hqz)))
  have sub : p ⊆ {x} := by
    intro y hy
    have hm : y ∈ insert x q := he ▸ mem_insert_of_mem hy
    exact mem_singleton.mpr ((mem_insert.mp hm).resolve_right
      (fun hyq => disjoint_left.mp hd (hs hy) (hu hyq)))
  have := card_le_card sub
  rw [card_singleton] at this
  omega

end System

end A401266Lean
