import A401266Lean.Saturation
import A401266Lean.Restriction

/-! Degree counting in a simple graph. Its vertices and unordered edges
use the same finite sets as points and blocks in a triple system. -/

namespace A401266Lean.Graph
open Finset

variable {G : Family} {V : Points} {x y z : ℕ}

def adj (G : Family) (V : Points) (x : ℕ) :=
  (V.erase x).filter fun y => ({x,y} : Points) ∈ G

theorem mem_adj : y ∈ adj G V x ↔ (y ≠ x ∧ y ∈ V) ∧ ({x,y} : Points) ∈ G := by
  simp only [adj,mem_filter,mem_erase]

theorem adj_card (hg : G ⊆ V.powersetCard 2) (x : ℕ) :
    (adj G V x).card = degree G x := by
  have he : (adj G V x).image (fun y => ({x,y} : Points)) = G.filter (x ∈ ·) := by
    ext p
    constructor
    · intro hp
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨(mem_adj.mp hy).2,mem_insert_self _ _⟩
    · intro hp'
      obtain ⟨hp,hx⟩ := mem_filter.mp hp'
      obtain ⟨hs,h2⟩ := mem_powersetCard.mp (hg hp)
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h2
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with hx | hx <;> subst x
      · exact mem_image.mpr ⟨_,mem_adj.mpr ⟨⟨hab.symm,hs (by simp)⟩,hp⟩,rfl⟩
      · have eq : ({b,a} : Points) = {a,b} := by ext; simp [or_comm]
        exact mem_image.mpr ⟨a,mem_adj.mpr ⟨⟨hab,hs (by simp)⟩,eq.symm ▸ hp⟩,eq⟩
  unfold degree
  rw [← he,card_image_of_injOn]
  intro a ha b hb h
  change ({x,a} : Points) = {x,b} at h
  have hn := (mem_adj.mp ha).1.1
  have hmem : a ∈ ({x,b} : Points) := by rw [← h]; simp
  exact mem_singleton.mp ((mem_insert.mp hmem).resolve_left hn)

theorem triangle_of_edges (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : ({x,y} : Points) ∈ G) (hb : ({x,z} : Points) ∈ G)
    (hc : ({y,z} : Points) ∈ G) : ({x,y,z} : Points) ∈ triangles V G := by
  refine mem_triangles.mpr ⟨insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)),
    card_eq_three.mpr ⟨_,_,_,hxy,hxz,hyz,rfl⟩,?_⟩
  intro p hp
  obtain ⟨hs,h2⟩ := mem_powersetCard.mp hp
  obtain ⟨u,v,hn,rfl⟩ := card_eq_two.mp h2
  have hu := hs (mem_insert_self _ _)
  have hv := hs (by simp : v ∈ ({u,v} : Points))
  simp only [mem_insert,mem_singleton] at hu hv
  have flip (a b : ℕ) : ({a,b} : Points) = {b,a} := by ext; simp [or_comm]
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    first | contradiction | assumption | rw [flip]; assumption

theorem avoid_adj (hg : G ⊆ V.powersetCard 2) (ht : triangles V G = ∅)
    (hx : x ∈ V) : Free G (adj G V x) := by
  intro p hp hs
  obtain ⟨y,z,hn,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (hg hp)).2
  obtain ⟨⟨hy,hyv⟩,ha⟩ := mem_adj.mp (hs (mem_insert_self _ _))
  obtain ⟨⟨hz,hzv⟩,hb⟩ := mem_adj.mp (hs (by simp : z ∈ ({y,z} : Points)))
  have h := triangle_of_edges hx hyv hzv hy.symm hz.symm hn ha hb hp
  rw [ht] at h
  exact notMem_empty _ h

end A401266Lean.Graph
