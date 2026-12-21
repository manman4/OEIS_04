import A401266Lean.Residual
import A401266Lean.Consequences

/-! Paths of length two in the graph of unused pairs. The middle point
is listed first in both of the unordered pairs. -/

namespace A401266Lean
open Finset

variable {V : Points} {H : Family} {a b c : ℕ}

theorem System.leave_adj (h : System V H) {x : ℕ} (hx : x ∈ V) :
    Graph.adj (unused H V) V x = V.erase x \ neighbors H V x := by
  ext y
  rw [Graph.mem_adj,mem_sdiff,mem_erase]
  constructor
  · rintro ⟨hh,hp⟩
    refine ⟨hh,?_⟩
    intro hy
    obtain ⟨p,hr,hy⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hp).2 _ (mem_row.mp hr).2.2
      (insert_subset_insert _ (singleton_subset_iff.mpr hy))
  · rintro ⟨⟨hn,hy⟩,hm⟩
    refine ⟨⟨hn,hy⟩,mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hx (singleton_subset_iff.mpr hy),
        card_eq_two.mpr ⟨_,_,hn.symm,rfl⟩⟩,?_⟩⟩
    intro t ht hsub
    have hxt := hsub (mem_insert_self _ _)
    have hyt := hsub (by simp : y ∈ ({x,y} : Points))
    have hp : t.erase x ∈ row H (V.erase x) x := by
      refine mem_row.mpr ⟨erase_subset_erase _ (h.inside _ ht),?_,by rwa [insert_erase hxt]⟩
      rw [card_erase_of_mem hxt,h.triple _ ht]
    exact hm (mem_biUnion.mpr ⟨_,hp,mem_erase.mpr ⟨hn,hyt⟩⟩)

theorem System.leave_path (h : System V H) (hv : V.card = 11) :
    ∃ b ∈ V, ∃ a ∈ Graph.adj (unused H V) V b,
      ∃ c ∈ Graph.adj (unused H V) V b, a ≠ c := by
  obtain ⟨he,hd⟩ := h.eleven_unused hv
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (unused H V).card by omega)
  obtain ⟨hs,h2⟩ := mem_powersetCard.mp (mem_filter.mp hp).1
  obtain ⟨x,y,hn,rfl⟩ := card_eq_two.mp h2
  have hx := hs (mem_insert_self _ _)
  have hy := hs (by simp : y ∈ ({x,y} : Points))
  have ha : y ∈ Graph.adj (unused H V) V x := Graph.mem_adj.mpr ⟨⟨hn.symm,hy⟩,hp⟩
  have hh := hd x hx
  rw [← h.leave_adj hx] at hh
  have hpos := card_pos.mpr (show (Graph.adj (unused H V) V x).Nonempty from ⟨y,ha⟩)
  obtain ⟨t,ht,hc⟩ := exists_subset_card_eq
    (show 2 ≤ (Graph.adj (unused H V) V x).card by omega)
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
  exact ⟨x,hx,i,ht (mem_insert_self _ _),j,ht (by simp),hij⟩

theorem Saturated.close_path (sat : Saturated V H) (h : System V H)
    (hb : b ∈ V) (ha : a ∈ Graph.adj (unused H V) V b)
    (hc : c ∈ Graph.adj (unused H V) V b) (hn : a ≠ c) :
    ∃ d ∈ V \ ({a,b,c} : Points), insert d ({a,c} : Points) ∈ H := by
  have hng := Graph.avoid_adj (G := unused H V) (filter_subset _ _) (sat.no_triangle h) hb
  have hna : ({a,c} : Points) ∉ unused H V :=
    fun hmem => hng _ hmem (insert_subset ha (singleton_subset_iff.mpr hc))
  have hav := (Graph.mem_adj.mp ha).1.2
  have hcv := (Graph.mem_adj.mp hc).1.2
  have hp : ({a,c} : Points) ∈ V.powersetCard 2 := mem_powersetCard.mpr
    ⟨insert_subset hav (singleton_subset_iff.mpr hcv),card_eq_two.mpr ⟨_,_,hn,rfl⟩⟩
  have hex : ∃ t ∈ H, ({a,c} : Points) ⊆ t := by
    by_contra! hnone
    exact hna (mem_filter.mpr ⟨hp,hnone⟩)
  obtain ⟨t,ht,hsub⟩ := hex
  have h1 : (t \ ({a,c} : Points)).card = 1 := by
    rw [card_sdiff_of_subset hsub,h.triple _ ht,(mem_powersetCard.mp hp).2]
  obtain ⟨d,he⟩ := card_eq_one.mp h1
  have hd := mem_sdiff.mp (show d ∈ t \ ({a,c} : Points) by rw [he]; simp)
  have hnb : b ∉ t := fun hbt => (mem_filter.mp (Graph.mem_adj.mp ha).2).2 _ ht
    (insert_subset hbt (singleton_subset_iff.mpr (hsub (mem_insert_self _ _))))
  refine ⟨d,mem_sdiff.mpr ⟨h.inside _ ht hd.1,?_⟩,?_⟩
  · have hdb : d ≠ b := fun e => hnb (e ▸ hd.1)
    simp only [mem_insert,mem_singleton]
    have hh := hd.2
    simp only [mem_insert,mem_singleton] at hh
    tauto
  · have hEq := union_sdiff_of_subset hsub
    rw [he,union_comm,singleton_union] at hEq
    rwa [hEq]

end A401266Lean
