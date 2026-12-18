import A403799Lean.Incidence

/-! Decompose every colour into cherry arms, bases and outside edges. -/
namespace A403799
open Finset
variable {n k : ℕ} (c : Coloring n k)

def base (v : Fin n) (p : PairSet n) := (support p).erase v
def baseCount (v : Fin n) (i : Fin k) :=
  ((centered c v).filter fun p => c (base v p) = i).card
def triEdges (p : PairSet n) := edges (support p)
def covered := (allCherries c).biUnion triEdges
def outside := edges (univ : Finset (Fin n)) \ covered c
def spare (i : Fin k) := ((outside c).filter fun e => c e = i).card

lemma base_facts {v : Fin n} {p} (hp : p ∈ centered c v) :
    base v p ∉ p ∧ triEdges p = insert (base v p) p := by
  obtain ⟨x,y,hx,hy,hxy,rfl,_⟩ := center_fields hp
  have hs : support ({{v,x},{v,y}} : PairSet n) = {v,x,y} := by
    rw [support_pair]; ext; simp; tauto
  have hb : base v ({{v,x},{v,y}} : PairSet n) = {x,y} := by
    rw [base,hs,erase_insert (by simp [hx.symm,hy.symm])]
  have hne : ∀ z, ({x,y} : Finset (Fin n)) ≠ {v,z} := by
    intro z he
    have : v ∈ ({x,y} : Finset (Fin n)) := by rw [he]; simp
    simp [hx.symm,hy.symm] at this
  rw [hb,triEdges,hs]
  refine ⟨by simp [hne],?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro a ha
    simp at ha
    rcases ha with rfl|rfl|rfl <;>
      simp [edges,hx.symm,hy.symm,hxy]
  · have ne : ({v,x} : Finset (Fin n)) ≠ {v,y} := by
      intro h
      have : x ∈ ({v,y} : Finset (Fin n)) := by rw [← h]; simp
      simp [hx,hxy] at this
    simp [edges,card_powersetCard,hx.symm,hy.symm,hxy,ne,hne]

lemma base_missing (hn : 4 ≤ n) (hc : Valid c) {v : Fin n} {p}
    (hp : p ∈ centered c v) : deg c v (c (base v p)) = 0 := by
  obtain ⟨hne,ht⟩ := base_facts c hp
  have he : base v p ∈ triEdges p := by rw [ht]; simp
  have hv : v ∈ support p := by
    obtain ⟨x,y,_,_,_,rfl,_⟩ := center_fields hp
    rw [support_pair]; simp
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro b hb
  obtain ⟨h,eq⟩ := mem_filter.mp hb
  obtain ⟨hv',h2⟩ := star_mem.mp h
  exact base_isolated hn hc (center_cherry hp) he hne h2
    ⟨v,mem_inter.mpr ⟨hv,hv'⟩⟩
    (by intro e; rw [← e,base] at hv'; exact notMem_erase _ _ hv') eq.symm

lemma center_disjoint :
    Set.PairwiseDisjoint (↑(univ : Finset (Fin n))) (centered c) := by
  intro v _ w _ hne
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨x,y,_,_,hxy,rfl,_⟩ := center_fields hp
  have hs := (mem_powersetCard.mp (mem_filter.mp hq).1).1
  have a := (star_mem.mp (hs (show ({v,x} : Finset (Fin n)) ∈ ({{v,x},{v,y}} : PairSet n) by simp))).1
  have b := (star_mem.mp (hs (show ({v,y} : Finset (Fin n)) ∈ ({{v,x},{v,y}} : PairSet n) by simp))).1
  simp [hne.symm] at a b
  exact hxy (a.symm.trans b)

lemma triangle_disjoint (hn : 4 ≤ n) (hc : Valid c) :
    Set.PairwiseDisjoint (↑(allCherries c) : Set (PairSet n)) (triEdges (n := n)) := by
  have ch : ∀ p ∈ allCherries c, Cherry c p := by
    intro p h
    obtain ⟨_,_,hp⟩ := mem_biUnion.mp h
    exact center_cherry hp
  intro p hp q hq hne
  apply disjoint_left.mpr
  intro e he he'
  obtain ⟨hs,h2⟩ := mem_powersetCard.mp he
  have a := card_le_card (subset_inter hs (mem_powersetCard.mp he').1)
  have b := triangles_linear hn hc (ch p hp) (ch q hq) hne
  omega

lemma sum_centers (hn : 4 ≤ n) (hc : Valid c) :
    ∑ v, countAt c v = (allCherries c).card := by
  simp only [allCherries,card_biUnion (center_disjoint c),centered_card c hn hc]

lemma sum_col_centers (hn : 4 ≤ n) (hc : Valid c) :
    ∑ i, numCenters c i = (allCherries c).card := by
  rw [← sum_centers c hn hc]
  exact switch_count (fun i v => deg c v i = 2)

lemma outside_total (hn : 4 ≤ n) (hc : Valid c) :
    (outside c).card + 3*(allCherries c).card = n.choose 2 := by
  have h : covered c ⊆ edges univ := by
    intro e he
    obtain ⟨p,_,h⟩ := mem_biUnion.mp he
    exact powersetCard_mono (subset_univ _) h
  have hh : (covered c).card = 3*(allCherries c).card := by
    apply packed_edges hn hc
    intro p hp
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hp
    exact center_cherry h
  rw [← hh,outside,card_sdiff_add_card_eq_card h,edges,card_powersetCard,card_univ,Fintype.card_fin]

lemma local_contribution (hn : 4 ≤ n) (hc : Valid c) (v : Fin n) (i : Fin k) :
    ∑ p ∈ centered c v, ((triEdges p).filter fun e => c e = i).card =
      (if deg c v i = 2 then 2 else 0) + baseCount c v i := by
  have h : ∀ p ∈ centered c v, ((triEdges p).filter fun e => c e = i).card =
      (if p = localEdges c v i then 2 else 0) + (if c (base v p) = i then 1 else 0) := by
    intro p hp
    obtain ⟨hne,ht⟩ := base_facts c hp
    have h2 := (mem_powersetCard.mp (mem_filter.mp hp).1).2
    have q : (p.filter fun e => c e = i).card = if p = localEdges c v i then 2 else 0 := by
      split_ifs with he
      · rw [filter_true_of_mem (fun e he' => (mem_filter.mp (show e ∈ localEdges c v i by rw [← he]; exact he')).2),h2]
      · apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro e hx
        obtain ⟨he',eq⟩ := mem_filter.mp hx
        rw [centered_image c hn hc] at hp
        obtain ⟨j,_,rfl⟩ := mem_image.mp hp
        exact he (by rw [← eq,(mem_filter.mp he').2])
    rw [ht,filter_insert]
    have nz : base v p ∉ p.filter (fun e => c e = i) := fun h => hne (mem_filter.mp h).1
    by_cases h : c (base v p) = i
    · rw [if_pos h,if_pos h,card_insert_of_notMem nz,q]
    · rw [if_neg h,if_neg h,q,add_zero]
  have mem : localEdges c v i ∈ centered c v ↔ deg c v i = 2 :=
    ⟨fun h => (mem_powersetCard.mp (mem_filter.mp h).1).2,
     fun h => local_pair c (Subset.refl _) h⟩
  rw [sum_congr rfl h,sum_add_distrib,sum_ite_eq']
  simp [mem,baseCount,← sum_filter]

theorem decomposition (hn : 4 ≤ n) (hc : Valid c) (i : Fin k) :
    3*numCenters c i + missing c i + 2*(∑ v, baseCount c v i) + 2*spare c i = n := by
  let val := fun e => if c e = i then 1 else 0
  have hs : (fibre c i).card = (∑ e ∈ covered c, val e) + spare c i := by
    have sub : covered c ⊆ edges univ := by
      intro e he
      obtain ⟨p,_,h⟩ := mem_biUnion.mp he
      exact powersetCard_mono (subset_univ _) h
    have a := sum_sdiff sub (f := val)
    rw [add_comm]
    simpa [val,← sum_filter,fibre,spare,outside] using a.symm
  rw [covered,sum_biUnion (triangle_disjoint c hn hc),allCherries,
    sum_biUnion (center_disjoint c)] at hs
  have hf : ∀ p, ∑ e ∈ triEdges p, val e = ((triEdges p).filter fun e => c e = i).card := by
    intro p; simp [val,← sum_filter]
  simp only [hf,local_contribution c hn hc,sum_add_distrib] at hs
  have id : (∑ v, if deg c v i = 2 then 2 else 0) = 2*numCenters c i := by
    rw [← sum_filter]; simp [numCenters,mul_comm]
  rw [id] at hs
  have h := color_identity c hn hc i
  omega

end A403799
