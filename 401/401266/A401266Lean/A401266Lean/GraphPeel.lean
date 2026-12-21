import A401266Lean.GraphBound

/-! Deleting the three vertices of a triangle costs at most one crossing
edge per outside vertex, plus the three internal edges. -/

namespace A401266Lean.Graph
open Finset

variable {V T : Points} {G : Family}

theorem one_neighbor (hl : System V (triangles V G)) (ht : T ∈ triangles V G)
    {x : ℕ} (hx : x ∈ V \ T) : (adj G V x ∩ T).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  by_contra hne
  obtain ⟨hya,hyt⟩ := mem_inter.mp hy
  obtain ⟨hza,hzt⟩ := mem_inter.mp hz
  obtain ⟨⟨hyx,hyv⟩,hxy⟩ := mem_adj.mp hya
  obtain ⟨⟨hzx,hzv⟩,hxz⟩ := mem_adj.mp hza
  have hs : ({y,z} : Points) ⊆ T := insert_subset hyt (singleton_subset_iff.mpr hzt)
  have hc : ({y,z} : Points).card = 2 := card_eq_two.mpr ⟨_,_,hne,rfl⟩
  have hyz := (mem_triangles.mp ht).2.2 (mem_powersetCard.mpr ⟨hs,hc⟩)
  have h := triangle_of_edges (mem_sdiff.mp hx).1 hyv hzv hyx.symm hzx.symm hne hxy hxz hyz
  have he := linear_iff_unique_pair.mp hl.linear _ hc _ h _ ht (subset_insert _ _) hs
  exact (mem_sdiff.mp hx).2 (he ▸ mem_insert_self _ _)

theorem peel (hg : G ⊆ V.powersetCard 2) (hl : System V (triangles V G))
    (ht : T ∈ triangles V G) :
    G.card ≤ (restrict G (V \ T)).card + V.card := by
  let U := V \ T
  let C := fun x => (adj G V x ∩ T).image (fun y => ({x,y} : Points))
  have size : (U.biUnion C).card ≤ U.card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ U, 1 := sum_le_sum fun _ hx =>
        card_image_le.trans (one_neighbor hl ht hx)
      _ = _ := by simp
  have cross_mem {x y : ℕ} (hx : x ∈ V) (hn : x ∉ T) (hy : y ∈ T)
      (hxy : ({x,y} : Points) ∈ G) : ({x,y} : Points) ∈ U.biUnion C := by
    have hne : y ≠ x := fun h => hn (h ▸ hy)
    exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨hx,hn⟩,mem_image.mpr
      ⟨y,mem_inter.mpr ⟨mem_adj.mpr ⟨⟨hne,(mem_triangles.mp ht).1 hy⟩,hxy⟩,hy⟩,rfl⟩⟩
  have sub : G ⊆ (restrict G U ∪ T.powersetCard 2) ∪ U.biUnion C := by
    intro p hp
    obtain ⟨hs,h2⟩ := mem_powersetCard.mp (hg hp)
    obtain ⟨x,y,hn,rfl⟩ := card_eq_two.mp h2
    have hx := hs (mem_insert_self _ _)
    have hy := hs (by simp : y ∈ ({x,y} : Points))
    simp only [mem_union]
    by_cases hxt : x ∈ T <;> by_cases hyt : y ∈ T
    · exact Or.inl (Or.inr (mem_powersetCard.mpr
        ⟨insert_subset hxt (singleton_subset_iff.mpr hyt),card_eq_two.mpr ⟨_,_,hn,rfl⟩⟩))
    · have he : ({x,y} : Points) = {y,x} := by ext; simp [or_comm]
      exact Or.inr (he.symm ▸ cross_mem hy hyt hxt (he ▸ hp))
    · exact Or.inr (cross_mem hx hxt hyt hp)
    · exact Or.inl (Or.inl (mem_restrict.mpr ⟨hp,insert_subset (mem_sdiff.mpr ⟨hx,hxt⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hy,hyt⟩))⟩))
  obtain ⟨hs,h3,_⟩ := mem_triangles.mp ht
  have hu : U.card = V.card - 3 := by rw [show U = V \ T from rfl,card_sdiff_of_subset hs,h3]
  have hv := card_le_card hs
  have h := (card_le_card sub).trans (card_union_le _ _)
  have h' := card_union_le (restrict G U) (T.powersetCard 2)
  rw [card_powersetCard,h3,show Nat.choose 3 2 = 3 by decide] at h'
  change G.card ≤ (restrict G U).card + V.card
  omega

end A401266Lean.Graph
