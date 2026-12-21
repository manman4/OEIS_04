import A401266Lean.CubicParts
import A401266Lean.CubicSupport

/-! If there is no triangle, extend a vertex neighbourhood to an
independent four-set. Its centre then violates the outside degree bound. -/

namespace A401266Lean.CubicModel
open Finset
open scoped Classical

variable {S T U Q : Points} {D B : Family} {d w u v : ℕ}

variable (h : CubicModel S D B)
include h

theorem has_triangle : (triangles S D).Nonempty := by
  by_contra hn
  have he := not_nonempty_iff_eq_empty.mp hn
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by rw [h.size]; decide)
  let N := Graph.adj D S x
  have cn : N.card = 3 := (Graph.adj_card h.graph x).trans (h.cubic x hx)
  have sub : N ⊆ S := fun _ hm => (Graph.mem_adj.mp hm).1.2
  have nx : x ∉ N := fun hm => (Graph.mem_adj.mp hm).1.1 rfl
  let F := fun a => (Graph.closed D S a).erase x
  have cost : ∀ a ∈ N, (F a).card = 3 := by
    intro a ha
    have mem := Graph.closed_symm hx (mem_insert_of_mem ha : a ∈ Graph.closed D S x)
    unfold F
    rw [card_erase_of_mem mem,Graph.closed_size h.graph (h.cubic a (sub ha))]
  have le : (N.biUnion F).card ≤ 9 := by
    have hb : (N.biUnion F).card ≤ ∑ a ∈ N, (F a).card := card_biUnion_le
    rw [sum_const_nat cost,cn] at hb
    exact hb
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (S.erase x \ N.biUnion F).card by
    have := le_card_sdiff (N.biUnion F) (S.erase x)
    rw [card_erase_of_mem hx,h.size] at this
    omega)
  obtain ⟨hw,hm⟩ := mem_sdiff.mp hw
  obtain ⟨wx,ws⟩ := mem_erase.mp hw
  have hw' : ∀ a ∈ N, w ∉ Graph.closed D S a := fun a ha hw =>
    hm (mem_biUnion.mpr ⟨a,ha,mem_erase.mpr ⟨wx,hw⟩⟩)
  have wn : w ∉ N := fun h' => hw' _ h' (mem_insert_self _ _)
  have hf := Graph.extend_free h.graph ws (Graph.avoid_adj h.graph he hx) hw'
  have cap := (h.four_split (insert_subset ws sub)
    (by rw [card_insert_of_notMem wn,cn]) hf).2.2.1 x
    (mem_sdiff.mpr ⟨hx,by simp [nx,wx.symm]⟩)
  have hs : N ⊆ hits D (insert w N) x := by
    intro a ha
    apply mem_hits.mpr
    refine ⟨mem_insert_of_mem ha,?_⟩
    rw [show ({a,x} : Points) = {x,a} by ext; simp [or_comm]]
    exact (Graph.mem_adj.mp ha).2
  have := (card_le_card hs).trans cap
  omega

theorem edges : D.card = 18 := by
  have hs : ∀ e ∈ D, (e ∩ S).card = 2 := by
    intro e he
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp (h.graph he)
    rwa [inter_eq_left.mpr hsub]
  have hd := degree_sum_on D S
  rw [sum_const_nat h.cubic,sum_const_nat hs,h.size] at hd
  omega

end A401266Lean.CubicModel
