import A403799Lean.Components

/-! The five-point lemma used both by the rooted search and by the fast filters. -/
namespace A403799
open Finset
variable {n k : ℕ} {c : Coloring n k} {s : Finset (Fin n)}
lemma triple_in {p} (hp : p ∈ allCherries c) : Cherry c p := by
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hp; exact center_cherry h

def inside (c : Coloring n k) (s : Finset (Fin n)) :=
  (allCherries c).filter fun p => support p ⊆ s

theorem five_points (hn : 4 ≤ n) (hc : Valid c) (hs : s.card = 5)
    {p q} (hp : p ∈ inside c s) (hq : q ∈ inside c s) (ne : p ≠ q) :
    (support p ∩ support q).card = 1 ∧ support p ∪ support q = s ∧
    inside c s = {p,q} := by
  obtain ⟨a,sub⟩ := mem_filter.mp hp
  obtain ⟨b,sub'⟩ := mem_filter.mp hq
  have cp := triple_in a
  have cq := triple_in b
  have le := triangles_linear hn hc cp cq ne
  have h := card_union_add_card_inter (support p) (support q)
  rw [cp.2,cq.2] at h
  have t := union_subset sub sub'
  have u := card_le_card t
  have eq := eq_of_subset_of_card_le t (by omega)
  refine ⟨by omega,eq,Subset.antisymm ?_ ?_⟩
  · intro r hr
    by_contra hne
    simp at hne
    obtain ⟨d,subr⟩ := mem_filter.mp hr
    have cr := triple_in d
    have x := triangles_linear hn hc cr cp hne.1
    have y := triangles_linear hn hc cr cq hne.2
    have w : support r ⊆ (support r ∩ support p) ∪ (support r ∩ support q) := by
      intro v hv
      have hv' := subr hv
      rw [← eq] at hv'
      simp only [mem_union,mem_inter] at hv' ⊢
      tauto
    have g := (card_le_card w).trans (card_union_le _ _)
    rw [cr.2] at g
    omega
  · intro r hr; simp at hr; rcases hr with rfl|rfl <;> assumption

theorem no_outside_pair (hn : 4 ≤ n) (hc : Valid c) (hs : s.card = 5)
    {p} (hp : p ∈ inside c s) (he : s \ support p ∈ outside c) :
    inside c s = {p} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr hp)
  intro q hq
  rw [mem_singleton]
  by_contra ne
  have h := (five_points hn hc hs hp hq (Ne.symm ne)).2.1
  have sub : s \ support p ⊆ support q := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    rw [← h] at a
    exact (mem_union.mp a).resolve_left b
  exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨q,(mem_filter.mp hq).1,
    mem_powersetCard.mpr ⟨sub,(alone_outside he).1⟩⟩)

def freePoints (f : Coloring n k) (i : Fin k) :=
  univ \ (armSet f i).biUnion support

lemma free_size (hn : 4 ≤ n) (hc : Valid c) (i : Fin k) :
    (freePoints c i).card = n-3*numCenters c i := by
  rw [freePoints,card_sdiff_of_subset (subset_univ _),arm_cover_size c hn hc,
    card_univ,Fintype.card_fin]

lemma base_free (hn : 4 ≤ n) (hc : Valid c) {i v p} (hp : p ∈ centered c v)
    (eq : c (base v p) = i) : support p ⊆ freePoints c i := by
  intro x hx
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro h
  obtain ⟨q,hq,ha⟩ := mem_biUnion.mp h
  by_cases e : x = v
  · subst x
    obtain ⟨b,_,hb,h2,col⟩ := arms_incident hq ha
    exact absent_disjoint (eq ▸ base_missing c hn hc hp) h2 col hb
  · exact disjoint_left.mp (alone_disjoint hq (alone_base hn hc hp) eq)
      ha (mem_erase.mpr ⟨e,hx⟩)

end A403799
