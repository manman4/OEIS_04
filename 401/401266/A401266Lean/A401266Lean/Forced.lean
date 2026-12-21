import A401266Lean.CutRows

/-! Consequences of a hypothetical saturated system of order eleven
with no independent six-set. -/

namespace A401266Lean
open Finset

structure BadEleven (V : Points) (H : Family) : Prop where
  sys : System V H
  sat : Saturated V H
  size : V.card = 11
  small : alpha V H ≤ 5

def Link (V : Points) (H : Family) (x y : ℕ) := ({x,y} : Points) ∈ unused H V

variable {H : Family} {V : Points} {x y z a b c d p q : ℕ}

theorem Link.flip (h : Link V H x y) : Link V H y x := by
  unfold Link
  rwa [show ({y,x} : Points) = {x,y} by ext; simp [or_comm]]

theorem Link.left (h : Link V H x y) : x ∈ V :=
  (mem_powersetCard.mp (mem_filter.mp h).1).1 (mem_insert_self _ _)

theorem Link.ne (h : Link V H x y) : x ≠ y := by
  have hc := (mem_powersetCard.mp (mem_filter.mp h).1).2
  rintro rfl
  simp at hc

theorem Link.adj (h : Link V H x y) : y ∈ Graph.adj (unused H V) V x :=
  Graph.mem_adj.mpr ⟨⟨h.ne.symm,h.flip.left⟩,h⟩

theorem BadEleven.extend (bad : BadEleven V H) (h : Link V H x y) :
    ∃ z, Link V H x z ∧ z ≠ y := by
  have hd := (bad.sys.eleven_unused bad.size).2 x h.left
  rw [← bad.sys.leave_adj h.left] at hd
  have hp := card_pos.mpr (show (Graph.adj (unused H V) V x).Nonempty from ⟨y,h.adj⟩)
  have hc := card_erase_of_mem h.adj
  obtain ⟨z,hz⟩ := card_pos.mp
    (show 0 < ((Graph.adj (unused H V) V x).erase y).card by omega)
  exact ⟨z,(Graph.mem_adj.mp (mem_erase.mp hz).2).2,(mem_erase.mp hz).1⟩

theorem Link.avoid (hp : Link V H a p) (hb : p ≠ b)
    (ht : insert d ({a,c} : Points) ∈ H) :
    p ∈ V \ insert d ({a,b,c} : Points) := by
  have hnt : p ∉ insert d ({a,c} : Points) := fun h =>
    (mem_filter.mp hp).2 _ ht (insert_subset (by simp) (singleton_subset_iff.mpr h))
  refine mem_sdiff.mpr ⟨hp.flip.left,?_⟩
  simp only [mem_insert,mem_singleton] at hnt ⊢
  tauto

theorem BadEleven.force (bad : BadEleven V H) (hap : Link V H a p)
    (hba : Link V H b a) (hbc : Link V H b c) (hcq : Link V H c q)
    (hpb : p ≠ b) (hac : a ≠ c) (hqb : q ≠ b) :
    p ≠ q ∧ insert b ({p,q} : Points) ∈ H := by
  obtain ⟨d,hd,ht,_,_,A,B,hu,hab,hA,hB,hcut⟩ :=
    bad.sat.eleven_cut bad.sys bad.size bad.small hba.left hba.adj hbc.adj hac
  let Q : Points := {a,b,c}
  let W := V \ insert d Q
  have h3 : Q.card = 3 :=
    card_eq_three.mpr ⟨_,_,_,hba.ne.symm,hac,hbc.ne,rfl⟩
  have dis : Disjoint Q W := disjoint_sdiff_self_right.mono_left (subset_insert _ _)
  have ha : a ∈ Q := by simp [Q]
  have hc : c ∈ Q := by simp [Q]
  have hp := bad.sys.hole h3 dis hcut hu hab hB ha (hap.avoid hpb ht) hap
  have ht' : insert d ({c,a} : Points) ∈ H := by
    rwa [show ({c,a} : Points) = {a,c} by ext; simp [or_comm]]
  have hq := bad.sys.hole h3 dis hcut hu hab hB hc
    (by
      have he : ({c,b,a} : Points) = Q := by ext; simp only [Q,mem_insert,mem_singleton]; tauto
      have hy := hcq.avoid hqb ht'
      rw [he] at hy
      exact hy) hcq
  have hsub : A ⊆ W := by rw [show W = A ∪ B from hu.symm]; exact subset_union_left
  have cover := side_pairs hcut hsub hab
  have miss : ∀ u ∈ Q, ∀ v ∈ A, Link V H u v → A.erase v ∈ row H A u := by
    intro u hu' v hv h
    have hh := bad.sys.side_size h3 (dis.mono_right hsub) (Or.inl hA) cover hu'
    rw [hA] at hh
    obtain ⟨t,hmem⟩ := card_pos.mp (show 0 < (row H A u).card by omega)
    have hs : t ⊆ A.erase v := fun z hz => mem_erase.mpr
      ⟨fun he => unused_misses h hmem (he ▸ hz),(mem_row.mp hmem).1 hz⟩
    have eq := eq_of_subset_of_card_le hs (by
      rw [card_erase_of_mem hv,hA,(mem_row.mp hmem).2.1])
    rwa [← eq]
  have hne : p ≠ q := by
    rintro rfl
    exact disjoint_left.mp (bad.sys.rows_disjoint
      (disjoint_left.mp (dis.mono_right hsub) ha) hac) (miss _ ha _ hp hap) (miss _ hc _ hq hcq)
  have hpair := cover (mem_powersetCard.mpr
    ⟨insert_subset hp (singleton_subset_iff.mpr hq),card_eq_two.mpr ⟨_,_,hne,rfl⟩⟩)
  obtain ⟨u,hu',hr⟩ := mem_biUnion.mp hpair
  change u ∈ ({a,b,c} : Points) at hu'
  simp only [mem_insert,mem_singleton] at hu'
  refine ⟨hne,?_⟩
  rcases hu' with hu'|hu'|hu' <;> subst u
  · exact (unused_misses hap hr (mem_insert_self _ _)).elim
  · exact (mem_row.mp hr).2.2
  · exact (unused_misses hcq hr (by simp)).elim

end A401266Lean
