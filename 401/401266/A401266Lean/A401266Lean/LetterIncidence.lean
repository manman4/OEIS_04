import A401266Lean.LetterCounts

namespace A401266Lean.FourLetters
open Finset

variable {S : Points} {i j k l : ℕ}

private theorem avoid (hf : Free blocks S) {q : Quad} (hq : q ∈ orders)
    (n : ℕ) (hn : n ∈ (range 9).erase 0) : ¬rule n q ⊆ S :=
  hf _ (mem_biUnion.mpr ⟨n,hn,mem_image.mpr ⟨q,hq,rfl⟩⟩)

theorem independent_vertices (hf : Free blocks S)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (he : edge i j ∈ S) (h : i ∈ S) : j ∉ S := by
  have ex : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∃ c ∈ I, ∃ d ∈ I, (a,b,c,d) ∈ orders := by
    decide +kernel
  obtain ⟨c,_,d,_,hq⟩ := ex i hi j hj hne
  intro h'
  exact avoid hf hq 1 (by decide) (insert_subset h (insert_subset h' (singleton_subset_iff.mpr he)))

theorem two_targets (hf : Free blocks S) (hq : (i,j,k,l) ∈ orders)
    (hj : arr i j ∈ S) (hk : arr i k ∈ S) : (I ∩ S).erase i ⊆ {j,k} := by
  have cover : ∀ p ∈ orders, let (a,b,c,d) := p; (d,a,b,c) ∈ orders ∧ I = {a,b,c,d} := by decide +kernel
  obtain ⟨hp,he⟩ : (l,i,j,k) ∈ orders ∧ I = {i,j,k,l} := cover _ hq
  have hn : l ∉ S := fun h => avoid hf hp 2 (by decide)
    (insert_subset h (insert_subset hj (singleton_subset_iff.mpr hk)))
  intro x hx
  obtain ⟨hi,hx⟩ := mem_erase.mp hx
  obtain ⟨h,h'⟩ := mem_inter.mp hx
  rw [he] at h
  simp only [mem_insert,mem_singleton] at h ⊢
  grind

theorem three_targets (hf : Free blocks S) (hq : (i,j,k,l) ∈ orders)
    (hj : arr i j ∈ S) (hk : arr i k ∈ S) (hl : arr i l ∈ S) : I ∩ S ⊆ {i} := by
  have cycle : ∀ p ∈ orders, let (a,b,c,d) := p; (a,c,d,b) ∈ orders ∧ (a,d,b,c) ∈ orders ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
    by decide +kernel
  obtain ⟨hp,hr,h1,h2,h3⟩ : (i,k,l,j) ∈ orders ∧ (i,l,j,k) ∈ orders ∧
      j ≠ k ∧ j ≠ l ∧ k ≠ l := cycle _ hq
  intro x hx
  by_cases h : x = i
  · simp [h]
  have he := mem_erase.mpr ⟨h,hx⟩
  have a := two_targets hf hq hj hk he
  have b := two_targets hf hp hk hl he
  have c := two_targets hf hr hl hj he
  simp only [mem_insert,mem_singleton] at a b c
  grind

theorem opposite_edge (hf : Free blocks S) (hq : (i,j,k,l) ∈ orders)
    (hj : j ∈ S) (he : edge k l ∈ S) : arr i j ∉ S := fun h =>
  avoid hf hq 3 (by decide) (insert_subset hj (insert_subset h (singleton_subset_iff.mpr he)))

theorem adjacent_edges (hf : Free blocks S) (hq : (i,j,k,l) ∈ orders)
    (hk : edge j k ∈ S) (hl : edge j l ∈ S) : arr i j ∉ S := fun h =>
  avoid hf hq 4 (by decide) (insert_subset h (insert_subset hk (singleton_subset_iff.mpr hl)))

theorem indegree_bound (hf : Free blocks S) (hi : i ∈ I) : s S i ≤ 2 := by
  have hb : ∀ a ∈ I, incoming a ∈ blocks := by decide +kernel
  have hc := system.triple _ (hb i hi)
  unfold s
  by_contra! h
  have he := eq_of_subset_of_card_le (inter_subset_left : incoming i ∩ S ⊆ incoming i)
    (by omega)
  have hx : incoming i ∩ S ⊆ S := inter_subset_right
  rw [he] at hx
  exact hf _ (hb i hi) hx

theorem no_triangle (hf : Free blocks S) (hq : (i,j,k,l) ∈ orders)
    (h1 : arr i j ∈ S) (h2 : arr j k ∈ S) : arr k i ∉ S := fun h =>
  avoid hf hq 8 (by decide) (insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr h)))

end A401266Lean.FourLetters
