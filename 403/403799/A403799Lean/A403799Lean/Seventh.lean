import A403799Lean.FivePoints

/-! After six parallel classes, every vertex has residual degree two.
If a seventh class exists, its five triangles are the entire list. -/
namespace A403799
open Finset

open scoped Classical
set_option maxHeartbeats 650000
noncomputable def residual (f : Paint) (i : Fin 13) :=
  ((univ : Finset (Fin 15)).powersetCard 3).filter fun s =>
    ∀ j ∈ (full f).erase i, ∀ p ∈ armSet f j, Compatible s (support p)

lemma saturated {f : Paint} (hf : Valid f) (ht : (full f).card = 7) :
    ∀ e ∈ edges (univ : Finset (Fin 15)), ∃ i ∈ full f, ∃ p ∈ armSet f i, e ∈ triEdges p := by
  have cnt := extra_count f
  have b := (case_bounds f hf).2.1
  have o := outside_total f (by decide) hf
  norm_num [Nat.choose] at o
  have out : outside f = ∅ := card_eq_zero.mp (by omega)
  have rem : extras f = ∅ := card_eq_zero.mp (by omega)
  intro e he
  have hit : e ∈ covered f := by
    by_contra no
    have x : e ∈ outside f := mem_sdiff.mpr ⟨he,no⟩
    rw [out] at x; contradiction
  obtain ⟨p,hp,ep⟩ := mem_biUnion.mp hit
  have fixp : p ∈ fixed f := by
    by_contra no
    have x : p ∈ extras f := mem_sdiff.mpr ⟨hp,no⟩
    rw [rem] at x; contradiction
  obtain ⟨i,hi,a⟩ := mem_biUnion.mp fixp
  exact ⟨i,hi,p,a,ep⟩

theorem seventh {f : Paint} (hf : Valid f) (ht : (full f).card = 7) (i) (hi : i ∈ full f) :
    residual f i = packed (armSet f i) ∧ (residual f i).card = 5 := by
  have eq : residual f i = packed (armSet f i) := by
    ext s
    constructor
    · intro hs
      obtain ⟨c,good⟩ := mem_filter.mp hs
      have size := (mem_powersetCard.mp c).2
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < s.card by omega)
      obtain ⟨p,hp,vp⟩ := mem_biUnion.mp
        (show v ∈ (armSet f i).biUnion support by rw [(parallel_cover f hf hi).2]; simp)
      refine mem_image.mpr ⟨p,hp,?_⟩
      symm
      apply eq_of_subset_of_card_le _ (by rw [size,(triple_in (arm_mem f hp).1).2])
      intro w hw
      by_cases same : w = v
      · rwa [same]
      let e : Finset (Fin 15) := {v,w}
      have z : e.card = 2 := by simp [e,same.symm]
      have es : e ⊆ s := by
        intro x hx; simp [e] at hx; rcases hx with rfl|rfl <;> assumption
      obtain ⟨j,hj,q,hq,eq⟩ := saturated hf ht e (mem_powersetCard.mpr ⟨subset_univ _,z⟩)
      have sub := (mem_powersetCard.mp eq).1
      have ji : j = i := by
        by_contra ne
        have h := good j (mem_erase.mpr ⟨ne,hj⟩) q hq
        have := card_le_card (subset_inter es sub)
        unfold Compatible at h
        omega
      subst j
      have pq : p = q := by
        by_contra ne
        exact disjoint_left.mp (arm_partition f (by decide) hf hp hq ne) vp (sub (by simp [e]))
      rw [pq]; exact sub (by simp [e])
    · intro hs
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
      have a := triple_in (arm_mem f hp).1
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,a.2⟩,?_⟩
      intro j hj q hq
      exact triangles_linear (by decide) hf a (triple_in (arm_mem f hq).1)
        (fun e => (mem_erase.mp hj).1 (arm_unique f (e.symm ▸ hq) hp))
  refine ⟨eq,?_⟩
  rw [eq,packed,card_image_iff.mpr _ ,(parallel_cover f hf hi).1]
  exact fun _ a _ b e => support_inj f (by decide) hf (arm_mem f a).1 (arm_mem f b).1 e
end A403799
