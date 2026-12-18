import A403799Lean.Decomposition

/-! The tight case and the obstruction on thirteen vertices. -/
namespace A403799
open Finset
variable {n k : ℕ} (c : Coloring n k)

lemma tight_vertex (hn : 4 ≤ n) (hk : k+2 = n) (hc : Valid c)
    (tight : (allCherries c).card = 2*n) (v : Fin n) :
    countAt c v = 2 ∧ missAt c v = 1 := by
  have h : ∀ w, 2 ≤ countAt c w := fun w => by
    rw [← centered_card c hn hc]; exact two_centers hn hc hk.le w
  have eq := sum_centers c hn hc
  have hh := vertex_identity c hn hc v
  have lo := h v
  suffices countAt c v ≤ 2 by omega
  by_contra! he
  have lt := sum_lt_sum (s := univ) (f := fun _ => 2) (g := countAt c)
    (fun w _ => h w) ⟨v,mem_univ _,he⟩
  rw [eq,tight] at lt
  simp [mul_comm] at lt

lemma tight_base (hn : 4 ≤ n) (hk : k+2 = n) (hc : Valid c)
    (tight : (allCherries c).card = 2*n) (i : Fin k) :
    ∑ v, baseCount c v i = 2*missing c i := by
  have a : ∀ v, baseCount c v i = if deg c v i = 0 then 2 else 0 := by
    intro v
    obtain ⟨b,m⟩ := tight_vertex c hn hk hc tight v
    unfold baseCount
    split_ifs with h
    · rw [filter_true_of_mem,centered_card c hn hc,b]
      intro p hp
      have sub : ({c (base v p),i} : Finset (Fin k)) ⊆
          univ.filter (fun j => deg c v j = 0) := by
        intro j hj
        simp at hj
        rcases hj with rfl|rfl
        · exact mem_filter.mpr ⟨mem_univ _,base_missing c hn hc hp⟩
        · exact mem_filter.mpr ⟨mem_univ _,h⟩
      by_contra hne
      have hc' := card_le_card sub
      unfold missAt at m
      simp [hne,m] at hc'
    · apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hp,eq⟩ := mem_filter.mp hp
      exact h (eq ▸ base_missing c hn hc hp)
  simp_rw [a]
  rw [← sum_filter]
  simp [missing,mul_comm]

theorem tight_equation (hn : 4 ≤ n) (hk : k+2 = n) (hc : Valid c)
    (tight : (allCherries c).card = 2*n) (i : Fin k) :
    3*numCenters c i + 5*missing c i + 2*spare c i = n := by
  have e := decomposition c hn hc i
  rw [tight_base c hn hk hc tight i] at e
  omega

lemma missing_total : ∑ i, missing c i = ∑ v, missAt c v :=
  switch_count (fun i v => deg c v i = 0)

lemma spare_total : ∑ i, spare c i = (outside c).card :=
  (card_eq_sum_card_fiberwise (s := outside c) (t := univ) (f := c)
    (fun x _ => mem_univ (c x))).symm

theorem thirteen : ¬ Feasible 13 11 := by
  rintro ⟨f,hf⟩
  obtain ⟨l,h⟩ := linear_lower (by decide) hf (by decide)
  have u := outside_total f (by decide) hf
  norm_num [Nat.choose] at h u
  have t : (allCherries f).card = 2*13 := by omega
  have m : ∀ i, missing f i = 2 := by
    intro i
    have a := tight_equation f (by decide) (by decide) hf t i
    have b : spare f i ≤ (outside f).card := card_le_card (filter_subset _ _)
    omega
  have e := missing_total f
  simp only [m,fun v => (tight_vertex f (by decide) (by decide) hf t v).2] at e
  norm_num at e

end A403799
