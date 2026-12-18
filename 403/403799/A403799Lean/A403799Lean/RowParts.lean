import A403799Lean.OrdinaryBlocks

/-! A colour row really partitions the points. Group each missing
point with the bases it owns, including the case of no bases. -/
namespace A403799
open Finset
abbrev Point := Fin 15
variable {f : Paint} {i : Fin 13} {m : Mark}

def blockAt (f : Paint) (i : Fin 13) (v : Point) := insert v (fan f i v)
def holes (f : Paint) (i : Fin 13) := univ.filter fun v => deg f v i = 0
def loose (f : Paint) (i : Fin 13) := (outside f).filter fun e => f e = i

lemma positive_missing (hf : Valid f) {v} (h : 0 < baseCount f v i) : v ∈ holes f i := by
  obtain ⟨p,hp⟩ := card_pos.mp h
  obtain ⟨a,b⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_univ _,b ▸ base_missing f (by decide) hf a⟩

lemma block_size (hf : Valid f) (i : Fin 13) (v : Point) :
    (blockAt f i v).card = 1 + 2*baseCount f v i := by
  let A := bottoms f i v
  have facts : ∀ p ∈ A, Alone f (base v p) ∧ f (base v p) = i :=
    fun p hp => ⟨alone_base (by decide) hf (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have d : Set.PairwiseDisjoint (↑A : Set (PairSet 15)) (base v) := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro x hx hy
    have x1 := facts p hp
    have x2 := facts q hq
    have eq := x1.1.2 _ (mem_powersetCard.mpr ⟨subset_univ _,x2.1.1⟩)
      (x2.2.trans x1.2.symm) ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
    exact ne (base_inj (by decide) hf (mem_filter.mp (show p ∈ A from hp)).1
      (mem_filter.mp (show q ∈ A from hq)).1 eq).1
  have eq : blockAt f i v = insert v (A.biUnion (base v)) := by
    ext x
    by_cases same : x = v
    · simp [same,blockAt]
    · simp [blockAt,fan,A,base,same]
  have nv : v ∉ A.biUnion (base v) := by simp [base]
  rw [eq,card_insert_of_notMem nv,card_biUnion d,
    sum_congr rfl (show ∀ p ∈ A, (base v p).card = 2 from fun p hp => (facts p hp).1.1)]
  simp [A,bottoms,baseCount,mul_comm,add_comm]

abbrev Part := PairSet 15 ⊕ (Finset Point ⊕ Point)
def parts (f : Paint) (i : Fin 13) : Finset Part :=
  (armSet f i).disjSum ((loose f i).disjSum (holes f i))
def region (f : Paint) (i : Fin 13) : Part → Finset Point :=
  Sum.elim support (Sum.elim id (blockAt f i))

lemma region_total (hf : Valid f) (i : Fin 13) :
    ∑ p ∈ parts f i, (region f i p).card = 15 := by
  have x : ∑ v ∈ holes f i, baseCount f v i = ∑ v, baseCount f v i := by
    apply sum_subset (subset_univ _)
    intro v _ no
    exact Nat.eq_zero_of_not_pos (fun h => no (positive_missing hf h))
  have a : ∀ p ∈ armSet f i, (support p).card = 3 :=
    fun _ hp => (triple_in (arm_mem f hp).1).2
  have w : ∀ e ∈ loose f i, e.card = 2 :=
    fun _ he => (alone_outside (mem_filter.mp he).1).1
  simp only [parts,Finset.sum_disjSum,region,Sum.elim_inl,Sum.elim_inr,id_eq,
    block_size hf,sum_congr rfl a,sum_congr rfl w,sum_add_distrib,← mul_sum,x,
    sum_const,nsmul_eq_mul,Nat.cast_id,arms_size]
  have eq := decomposition f (by decide) hf i
  change 3*numCenters f i + (holes f i).card + 2*(∑ v, baseCount f v i) +
    2*(loose f i).card = 15 at eq
  omega

theorem row_partition (hf : Valid f) (i : Fin 13) :
    Exact (parts f i) (fun p v => v ∈ region f i p) := by
  let A := parts f i
  let H := fun v => A.filter fun p => v ∈ region f i p
  have hit : ∀ v, 1 ≤ (H v).card := by
    intro v
    apply card_pos.mpr
    rcases component_cover (c := f) (by decide) hf i v with h|⟨p,hp,hv⟩|⟨e,he,eq,hv⟩|⟨w,p,hp,eq,hv⟩
    · exact ⟨.inr (.inr v),by simp [H,A,parts,holes,h,region,blockAt]⟩
    · exact ⟨.inl p,by simp [H,A,parts,hp,region,hv]⟩
    · exact ⟨.inr (.inl e),by simp [H,A,parts,loose,he,eq,region,hv]⟩
    · have hw := base_missing f (by decide) hf hp
      rw [eq] at hw
      have mem : v ∈ fan f i w := mem_biUnion.mpr
        ⟨p,mem_filter.mpr ⟨hp,eq⟩,(mem_erase.mp hv).2⟩
      exact ⟨.inr (.inr w),by simp [H,A,parts,holes,hw,region,blockAt,mem]⟩
  have total : ∑ v, (H v).card = 15 := by
    have eq : ∀ v, (H v).card = ∑ p ∈ A, if v ∈ region f i p then 1 else 0 :=
      fun v => by simp [H]
    simp_rw [eq]
    rw [sum_comm]
    simpa [A] using region_total hf i
  intro v
  have one : (H v).card = 1 := by
    by_contra ne
    have lt := sum_lt_sum (s := univ) (f := fun _ => 1) (g := fun x => (H x).card)
      (fun x _ => hit x) ⟨v,mem_univ _,lt_of_le_of_ne (hit v) (Ne.symm ne)⟩
    rw [total] at lt
    simp at lt
  obtain ⟨p,h⟩ := card_eq_one.mp one
  exact ⟨p,mem_filter.mp (show p ∈ H v by rw [h]; simp),fun q hq =>
    mem_singleton.mp (h ▸ (show q ∈ H v from mem_filter.mpr hq))⟩

end A403799
