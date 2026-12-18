import A403799Lean.Fifteen

/-! Parallel classes and limits on residual rows. -/
namespace A403799
open Finset
variable {n k : ℕ} (c : Coloring n k)

lemma arm_cover_size (hn : 4 ≤ n) (hc : Valid c) (i : Fin k) :
    ((armSet c i).biUnion support).card = 3*numCenters c i := by
  have dis : Set.PairwiseDisjoint (↑(armSet c i) : Set (PairSet n)) support :=
    fun _ hp _ hq h => arm_partition c hn hc hp hq h
  rw [card_biUnion dis]
  have eq : ∀ p ∈ armSet c i, (support p).card = 3 := by
    intro p hp
    obtain ⟨_,_,h⟩ := mem_biUnion.mp (arm_mem c hp).1
    exact (center_cherry h).2
  rw [sum_congr rfl eq, sum_const,arms_size]
  simp [mul_comm]

theorem parallel_cover (f : Paint) (hf : Valid f) {i} (hi : i ∈ full f) :
    (armSet f i).card = 5 ∧ (armSet f i).biUnion support = univ := by
  have h : numCenters f i = 5 := (mem_filter.mp hi).2
  refine ⟨(arms_size f i).trans h,?_⟩
  apply eq_univ_of_card
  rw [arm_cover_size f (by decide) hf,h,Fintype.card_fin]

lemma arm_unique {p i j} (a : p ∈ armSet c i) (b : p ∈ armSet c j) : i = j := by
  obtain ⟨_,_,h⟩ := mem_biUnion.mp (arm_mem c a).1
  have h2 := (mem_powersetCard.mp (mem_filter.mp h).1).2
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < p.card by omega)
  exact ((arm_mem c a).2 e he).symm.trans ((arm_mem c b).2 e he)

lemma arm_exists (hn : 4 ≤ n) (hc : Valid c) {p} (hp : p ∈ allCherries c) :
    ∃ i, p ∈ armSet c i := by
  obtain ⟨v,_,h⟩ := mem_biUnion.mp hp
  rw [centered_image c hn hc] at h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact ⟨i,mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,rfl⟩⟩

def fixed (f : Paint) := (full f).biUnion (armSet f)
def extras (f : Paint) := allCherries f \ fixed f

theorem extra_count (f : Paint) :
    (extras f).card + 5*(full f).card = (allCherries f).card := by
  have h : fixed f ⊆ allCherries f := by
    intro p hp
    obtain ⟨_,_,a⟩ := mem_biUnion.mp hp
    exact (arm_mem f a).1
  have eq : (fixed f).card = 5*(full f).card := by
    rw [fixed,card_biUnion]
    · have e : ∀ i ∈ full f, (armSet f i).card = 5 :=
        fun i hi => (arms_size f i).trans (mem_filter.mp hi).2
      rw [sum_congr rfl e]; simp [mul_comm]
    · intro i _ j _ ne
      exact disjoint_left.mpr fun p a b => ne (arm_unique f a b)
  rw [← eq]
  exact card_sdiff_add_card_eq_card h

/-- At t=7 all 35 triangles are fixed. At most one residual colour
can have seven base edges, since it consumes the whole excess budget. -/
theorem seven_bound (f : Paint) (hf : Valid f) (ht : (full f).card = 7)
    {i} (hi : i ∈ rest f) : 4 ≤ ∑ v, baseCount f v i := by
  obtain ⟨m,hm⟩ := mark_exists hf
  have b := extra_count f
  have u := (case_bounds f hf).2.1
  have e := (totals f m hf hm).2.1
  let F := fun j => ∑ v, baseCount f v j
  have ub : ∀ j, 5*F j ≤ 30 + excess f m j := by
    intro j
    have a := decomposition f (by decide) hf j
    have t := (mark_le f m hm j).1
    unfold F excess
    omega
  have fs : ∑ j, F j = 35 := by
    unfold F
    rw [sum_comm]
    simp only [base_sum,centered_card f (by decide) hf,sum_centers f (by decide) hf]
    omega
  have z : ∀ j ∈ full f, F j = 0 := by
    intro j hj
    have eq : numCenters f j = 5 := (mem_filter.mp hj).2
    have a := decomposition f (by decide) hf j
    unfold F; omega
  have rs : ∑ j ∈ rest f, F j = 35 := by
    have a := sum_sdiff (subset_univ (full f)) (f := F)
    rw [sum_eq_zero z,add_zero,fs] at a
    exact a
  have tot := sum_le_sum (s := (rest f).erase i) (fun j _ => ub j)
  rw [← mul_sum,sum_add_distrib,sum_const,card_erase_of_mem hi,nsmul_eq_mul] at tot
  have ex := sum_le_sum_of_subset (f := excess f m) (subset_univ ((rest f).erase i))
  have sz : (rest f).card = 6 := by
    rw [rest,card_sdiff_of_subset (subset_univ _),ht,card_univ,Fintype.card_fin]
  rw [← add_sum_erase _ _ hi] at rs
  change 4 ≤ F i
  norm_num [sz] at tot
  omega

end A403799
