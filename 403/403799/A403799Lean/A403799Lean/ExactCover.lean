import A403799Lean.Components

/-! Columns of the residual exact cover. Compact-row collisions retain
all original preimages when reconstructing the colouring. -/
namespace A403799
open Finset

def Exact {I X : Type} (S : Finset I) (covers : I → X → Prop) : Prop :=
  ∀ x, ∃! i, i ∈ S ∧ covers i x

theorem pivot {I X : Type} [DecidableEq I] {S : Finset I} {covers : I → X → Prop}
    (h : Exact S covers) (x : X) :
    ∃ i ∈ S, covers i x ∧ (∀ y, covers i y → ∀ j ∈ S.erase i, ¬ covers j y) ∧
      ∀ y, ¬ covers i y → ∃! j, j ∈ S.erase i ∧ covers j y := by
  obtain ⟨i,⟨hi,hx⟩,_⟩ := h x
  refine ⟨i,hi,hx,?_,?_⟩
  · intro y hy j hj hc
    exact (mem_erase.mp hj).1 ((h y).unique ⟨(mem_erase.mp hj).2,hc⟩ ⟨hi,hy⟩)
  · intro y hy
    obtain ⟨j,⟨hj,hc⟩,hu⟩ := h y
    exact ⟨j,⟨mem_erase.mpr ⟨fun e => hy (e ▸ hc),hj⟩,hc⟩,
      fun l hl => hu l ⟨(mem_erase.mp hl.1).2,hl.2⟩⟩

theorem compact_injective {I X K : Type} {S : Finset I} {covers : I → X → Prop}
    (h : Exact S covers) (nonempty : ∀ i ∈ S, ∃ x, covers i x)
    (key : I → K) (same : ∀ i j, key i = key j → ∀ x, covers i x → covers j x) :
    Set.InjOn key ↑S := by
  intro i hi j hj eq
  obtain ⟨x,hx⟩ := nonempty i hi
  exact (h x).unique ⟨hi,hx⟩ ⟨hj,same i j eq x hx⟩

variable (f : Paint) (m : Mark)
inductive Column (c : Paint) where
  | bottom (v : Fin 15) (p : PairSet 15) (h : p ∈ centered c v)
  | arm (p : PairSet 15) (h : p ∈ extras c)
  | edge (e : Finset (Fin 15)) (h : e ∈ outside c)
  | mark (v : Fin 15)

def covers (i : Fin 13) : Column f → Prop
  | .bottom v p _ => f (base v p) = i
  | .arm p _ => p ∈ armSet f i
  | .edge e _ => f e = i
  | .mark v => m v = i

lemma nonfull (hf : Valid f) {i : Fin 13}
    (h : 0 < missing f i ∨ 0 < spare f i) : i ∈ rest f := by
  simp only [rest,full,mem_sdiff,mem_univ,mem_filter,true_and]
  have := decomposition f (by decide) hf i
  omega

lemma zero_missing {n k} {c : Coloring n k} {v i} (h : deg c v i = 0) :
    0 < missing c i := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem exact_columns (hf : Valid f) (hm : Marked f m) : Exact (rest f) (covers f m) := by
  intro x
  cases x with
  | bottom v p hp =>
    exact ⟨_,⟨nonfull f hf (Or.inl (zero_missing (base_missing f (by decide) hf hp))),rfl⟩,
      fun _ h => Eq.symm h.2⟩
  | mark v =>
    exact ⟨_,⟨nonfull f hf (Or.inl (zero_missing (hm v).2)),rfl⟩,fun _ h => Eq.symm h.2⟩
  | edge e he =>
    have h : 0 < spare f (f e) := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
    exact ⟨_,⟨nonfull f hf (Or.inr h),rfl⟩,fun _ a => Eq.symm a.2⟩
  | arm p hp =>
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    obtain ⟨i,hi⟩ := arm_exists f (by decide) hf a
    exact ⟨i,⟨mem_sdiff.mpr ⟨mem_univ _,fun h => b (mem_biUnion.mpr ⟨i,h,hi⟩)⟩,hi⟩,
      fun j hj => arm_unique f hj.2 hi⟩

lemma column_nonempty (hf : Valid f) (hm : Marked f m) (i) (hi : i ∈ rest f) :
    ∃ x, covers f m i x := by
  by_contra! h
  have ha : numCenters f i = 0 := by
    rw [← arms_size,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro p hp
    have hn : p ∉ fixed f := by
      intro t
      obtain ⟨j,hj,q⟩ := mem_biUnion.mp t
      exact (mem_sdiff.mp hi).2 ((arm_unique f q hp) ▸ hj)
    exact h (.arm p (mem_sdiff.mpr ⟨(arm_mem f hp).1,hn⟩)) hp
  have hb : ∀ v, baseCount f v i = 0 := by
    intro v
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro p hp
    exact h (.bottom v p (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have hw : spare f i = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro e he
    exact h (.edge e (mem_filter.mp he).1) (mem_filter.mp he).2
  have a := decomposition f (by decide) hf i
  simp [ha,hb,hw] at a
  have b := (totals f m hf hm).1
  have d := (case_bounds f hf).2.1
  have z : marks m i = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    exact fun v hv => h (.mark v) (mem_filter.mp hv).2
  have u := single_le_sum (s := univ) (f := unmarked f m) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold unmarked at u
  simp only [z,a,tsub_zero] at u
  unfold unmarked at b
  omega

/-- For each star, the component's contribution to the three-times
defect is additive, so an over-budget prefix cannot be completed. -/
lemma star_cost (r D b u x w : ℕ) (cost : b + 2*u + x + w ≤ 3*D) (ex : x ≤ r) :
    (b ≥ 1 → 2+x ≤ min (2+r) (1+3*D)) ∧ (u ≥ 1 → x ≤ min r (3*D-2)) := by
  omega

lemma budget_prune {ι : Type} [DecidableEq ι] (S : Finset ι) (d : ι → ℕ)
    (pos : ∀ i ∈ S, 1 ≤ d i) (i : ι) (hi : i ∈ S) :
    d i + (S.card-1) ≤ ∑ j ∈ S, d j := by
  rw [← add_sum_erase _ _ hi]
  have h := sum_le_sum (s := S.erase i) (fun j hj => pos j (mem_erase.mp hj).2)
  simpa [card_erase_of_mem hi] using Nat.add_le_add_left h (d i)


/-- Restoring the same role choices restores the entire table on edges.
The values of the two functions on other inputs are irrelevant. -/
theorem reconstruction {n k} {c g : Coloring n k} (hn : 4 ≤ n) (hc : Valid c)
    (edge : ∀ e ∈ outside c, g e = c e)
    (bottom : ∀ v, ∀ p ∈ centered c v, g (base v p) = c (base v p))
    (arms : ∀ i, ∀ p ∈ armSet c i, ∀ e ∈ p, g e = i) : Valid g := by
  have eq : ∀ e ∈ edges (univ : Finset (Fin n)), g e = c e := by
    intro e he
    by_cases h : e ∈ covered c
    · obtain ⟨p,hp,hpe⟩ := mem_biUnion.mp h
      obtain ⟨i,hi⟩ := arm_exists c hn hc hp
      obtain ⟨v,_,hv⟩ := mem_biUnion.mp hp
      rw [(base_facts c hv).2] at hpe
      rcases mem_insert.mp hpe with rfl|a
      · exact bottom v p hv
      · exact (arms i p hi e a).trans ((arm_mem c hi).2 e a).symm
    · exact edge e (mem_sdiff.mpr ⟨he,h⟩)
  intro s hs
  have same : (edges s).image g = (edges s).image c :=
    image_congr (fun e h => eq e (powersetCard_mono (subset_univ _) h))
  rw [same]
  exact hc s hs

/-- Expanding a compact key by taking all matching rows contains the
original assignment, including ambiguous keys. -/
theorem all_lifts {I R K : Type} (key : R → K) (rows : I → Finset R)
    (chosen : I → R) (found : ∀ i, chosen i ∈ rows i)
    (test : (I → R) → Prop) (ok : test chosen) :
    ∃ g : I → R, (∀ i, g i ∈ rows i ∧ key (g i) = key (chosen i)) ∧ test g :=
  ⟨chosen,fun i => ⟨found i,rfl⟩,ok⟩

end A403799
