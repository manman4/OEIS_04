import A403799Lean.Fourteen

/-! Marking lemma and the defect budget for thirteen colours. -/
namespace A403799
open Finset

abbrev Paint := Coloring 15 13
abbrev Mark := Fin 15 → Fin 13
def Marked (c : Paint) (m : Mark) : Prop :=
  ∀ v, 2 ≤ baseCount c v (m v) ∧ deg c v (m v) = 0

lemma base_sum {n k} (c : Coloring n k) (v : Fin n) :
    ∑ i, baseCount c v i = (centered c v).card :=
  (card_eq_sum_card_fiberwise (s := centered c v) (t := univ)
    (f := fun p => c (base v p)) (fun x _ => mem_univ (c (base v x)))).symm

lemma mark_exists {c : Paint} (hc : Valid c) : ∃ m, Marked c m := by
  suffices ∀ v, ∃ i, 2 ≤ baseCount c v i ∧ deg c v i = 0 by
    choose m h using this
    exact ⟨m,h⟩
  intro v
  by_contra! h
  have le : ∀ i, baseCount c v i ≤ if deg c v i = 0 then 1 else 0 := by
    intro i
    by_cases ha : baseCount c v i = 0
    · rw [ha]; exact Nat.zero_le _
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero ha)
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    have e := base_missing c (by decide) hc h1
    rw [h2] at e
    rw [if_pos e]
    by_contra! hi
    exact h i hi e
  have a := sum_le_sum (s := univ) (fun i _ => le i)
  rw [base_sum,centered_card c (by decide) hc,← sum_filter] at a
  have b := vertex_identity c (by decide) hc v
  unfold missAt at b
  simp at a
  omega

variable (c : Paint) (m : Mark)
def marks (i : Fin 13) := (univ.filter fun v => m v = i).card
def unmarked (i : Fin 13) := missing c i - marks m i
def excess (i : Fin 13) := (∑ v, baseCount c v i) - 2*marks m i
def defect (i : Fin 13) := (marks m i + 2*unmarked c m i + excess c m i + spare c i)/3
def full := univ.filter fun i => numCenters c i = 5
def rest := univ \ full c

lemma mark_le (hm : Marked c m) (i : Fin 13) :
    marks m i ≤ missing c i ∧ 2*marks m i ≤ ∑ v, baseCount c v i := by
  constructor
  · apply card_le_card
    intro v hv
    obtain ⟨h,hv⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨h,hv ▸ (hm v).2⟩
  · have h : ∀ v, (if m v = i then 2 else 0) ≤ baseCount c v i := by
      intro v
      split_ifs with hv
      · rw [← hv]; exact (hm v).1
      · omega
    have a := sum_le_sum (s := univ) (fun v _ => h v)
    rw [← sum_filter] at a
    simpa [marks,mul_comm] using a

theorem row_budget (hc : Valid c) (hm : Marked c m) (i : Fin 13) :
    3*numCenters c i + 5*marks m i + unmarked c m i + 2*excess c m i + 2*spare c i = 15 ∧
    3*defect c m i = marks m i + 2*unmarked c m i + excess c m i + spare c i ∧
    2*defect c m i + numCenters c i + marks m i = 5 + unmarked c m i ∧
    (defect c m i = 0 ↔ numCenters c i = 5) := by
  obtain ⟨h1,h2⟩ := mark_le c m hm i
  have h := decomposition c (by decide) hc i
  unfold defect unmarked excess
  omega

theorem totals (hc : Valid c) (hm : Marked c m) :
    (∑ i, unmarked c m i) + 30 = (allCherries c).card ∧
    (∑ i, excess c m i) + 30 = (allCherries c).card ∧
    (∑ i, defect c m i) = 10 := by
  have mp : ∑ i, marks m i = 15 := by
    simpa [marks] using (card_eq_sum_card_fiberwise (s := univ) (t := univ)
      (f := m) (fun x _ => mem_univ (m x))).symm
  have hm1 := sum_congr (s₁ := univ) rfl (fun i _ =>
    show unmarked c m i + marks m i = missing c i from Nat.sub_add_cancel (mark_le c m hm i).1)
  have hm2 := sum_congr (s₁ := univ) rfl (fun i _ =>
    show excess c m i + 2*marks m i = ∑ v, baseCount c v i from Nat.sub_add_cancel (mark_le c m hm i).2)
  rw [sum_add_distrib,mp,missing_total] at hm1
  rw [sum_add_distrib,← mul_sum,mp,sum_comm] at hm2
  simp only [base_sum,centered_card c (by decide) hc,sum_centers c (by decide) hc] at hm2
  have v := sum_congr (s₁ := univ) rfl (fun v _ => vertex_identity c (by decide) hc v)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_centers c (by decide) hc] at v
  have d := sum_congr (s₁ := univ) rfl (fun i _ => (row_budget c m hc hm i).2.2.1)
  simp only [sum_add_distrib,← mul_sum,mp,sum_col_centers c (by decide) hc,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at d
  omega

theorem case_bounds (hc : Valid c) :
    30 ≤ (allCherries c).card ∧ (allCherries c).card ≤ 35 ∧
    3 ≤ (full c).card ∧ (full c).card ≤ 7 := by
  obtain ⟨m,hm⟩ := mark_exists hc
  obtain ⟨a,b⟩ := linear_lower (by decide) hc (by decide)
  norm_num [Nat.choose] at b
  have h : ∀ i, 1 ≤ defect c m i + if numCenters c i = 5 then 1 else 0 := by
    intro i
    have := (row_budget c m hc hm i).2.2.2
    split_ifs <;> omega
  have u : ∀ i, (if numCenters c i = 5 then 5 else 0) ≤ numCenters c i := by
    intro i; split_ifs <;> omega
  have p := sum_le_sum (s := univ) (fun i _ => h i)
  have q := sum_le_sum (s := univ) (fun i _ => u i)
  rw [sum_add_distrib,(totals c m hc hm).2.2,← sum_filter] at p
  rw [← sum_filter,sum_col_centers c (by decide) hc] at q
  unfold full
  simp at p q
  omega

theorem max_defect (hc : Valid c) (hm : Marked c m) (i : Fin 13) (hi : i ∈ rest c) :
    1 ≤ defect c m i ∧ defect c m i ≤ (full c).card - 2 := by
  have h : ∀ j ∈ rest c, 1 ≤ defect c m j := by
    intro j hj
    have := (row_budget c m hc hm j).2.2.2
    simp [rest,full] at hj
    omega
  have l := sum_le_sum (s := (rest c).erase i)
    (fun j hj => h j (mem_erase.mp hj).2)
  have r := sum_le_sum_of_subset (f := defect c m) (subset_univ (rest c))
  rw [← add_sum_erase _ _ hi,(totals c m hc hm).2.2] at r
  rw [sum_const,card_erase_of_mem hi,rest,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,nsmul_eq_mul] at l
  have lh : 13 - (full c).card - 1 ≤ ∑ j ∈ (rest c).erase i, defect c m j := by simpa [rest] using l
  have hi7 := (case_bounds c hc).2.2.2
  exact ⟨h i hi,by omega⟩

end A403799
