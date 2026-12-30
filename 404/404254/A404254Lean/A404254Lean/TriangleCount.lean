import A404254Lean.Six

/-! Count ordered triangles. Each orbit under cyclic rotation has
three elements, exactly one of which starts at its smallest label. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical

variable {G : Graph} {s : Vertices}

theorem rotate_sum (f : ℕ → ℕ → ℕ → ℕ) (s : Vertices) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f j k i) = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

theorem ordered_count (G : Graph) (s : Vertices) :
    ∃ m : ℕ, (∑ i ∈ s, ∑ j ∈ G.nbr s i, (G.nbr (G.nbr s i) j).card) = m + m + m := by
  let f := fun i j k : ℕ =>
    if G.adj i j ∧ G.adj i k ∧ G.adj j k ∧ i < j ∧ i < k then 1 else (0 : ℕ)
  have split (i j k : ℕ) :
      (if G.adj i j then (if G.adj i k then (if G.adj j k then 1 else 0) else 0) else 0) =
        f i j k + f j k i + f k i j := by
    dsimp [f]
    rw [show G.adj j i ↔ G.adj i j from flip,show G.adj k i ↔ G.adj i k from flip,
      show G.adj k j ↔ G.adj j k from flip]
    by_cases x : G.adj i j
    · by_cases y : G.adj i k
      · by_cases z : G.adj j k
        · have := ne x
          have := ne y
          have := ne z
          simp only [x,y,z,if_true,true_and]
          split_ifs <;> omega
        · simp [z]
      · simp [y]
    · simp [x]
  have row (i : ℕ) :
      (∑ j ∈ G.nbr s i, (G.nbr (G.nbr s i) j).card) =
      ∑ j ∈ s, ∑ k ∈ s, (f i j k + f j k i + f k i j) := by
    rw [nbr,sum_filter]
    apply sum_congr rfl
    intro j _
    simp_rw [← split]
    by_cases x : G.adj i j
    · simp only [x,if_true,nbr,card_eq_sum_ones,sum_filter]
    · simp [x]
  refine ⟨∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f i j k,?_⟩
  have rot := rotate_sum f s
  have rot' := rotate_sum (fun i j k => f j k i) s
  simp only [row,sum_add_distrib]
  rw [rot',rot]

theorem p6_limit (hf : G.free s 4) (h : G.hits s 6) : s.card ≤ 9 := by
  by_contra! z
  obtain ⟨t,ht,ct⟩ := exists_subset_card_eq (show 10 ≤ s.card from z)
  have a := free_sub ht hf
  have b := hits_sub ht h
  have row (i : ℕ) (hi : i ∈ t) :
      (∑ j ∈ G.nbr t i, (G.nbr (G.nbr t i) j).card) = 10 := by
    obtain ⟨d,e⟩ := p6_ten a b ct.ge hi
    rw [sum_congr (s₂:=G.nbr t i) (g:=fun _ => 2) rfl
      (fun _ hj => five_regular (nbr_small hi a b).1 e d hj)]
    simp [d]
  obtain ⟨m,hm⟩ := ordered_count G t
  rw [sum_congr (s₂:=t) (g:=fun _ => 10) rfl row] at hm
  simp [ct] at hm
  omega

theorem degree_nine {v : ℕ} (hf : G.free s 5) (h : G.hits s 6) (hv : v ∈ s) :
    (G.nbr s v).card ≤ 9 :=
  p6_limit (nbr_free hv hf) (hits_sub (nbr_subset ..) h)

end A404254Lean.Graph
