import A404254Lean.DutyBudget
import A404254Lean.CycleOrder
import A404254Lean.Supply
import A404254Lean.Ramsey

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}

namespace SixLink
variable (g : G.SixLink s x L D)
include g

theorem totalDuties : 10 ≤ ∑ i ∈ L, (G.nbr L i).card := by
  let f := fun (i j z : ℕ) => if G.adj z i ∧ G.adj z j then 1 else (0 : ℕ)
  have upper (i) (m : i ∈ L) (j) (n : j ∈ G.nbr L i) :
      (∑ z ∈ D, f i j z) ≤ 1 := by
    obtain ⟨jl,ij⟩ := mem_filter.mp n
    simp only [f,← sum_filter,← card_eq_sum_ones]
    apply card_le_one.mpr
    intro z hz w hw
    obtain ⟨dz,zi,zj⟩ := mem_filter.mp hz
    obtain ⟨dw,wi,wj⟩ := mem_filter.mp hw
    exact g.dutyUnique m jl ij dz dw zi zj wi wj
  have lower (z) (m : z ∈ D) : 2 ≤ ∑ i ∈ L, ∑ j ∈ G.nbr L i, f i j z := by
    obtain ⟨i,h,j,n,ij⟩ := g.hasDuty m
    obtain ⟨il,zi⟩ := mem_filter.mp h
    obtain ⟨jl,zj⟩ := mem_filter.mp n
    let F := fun i => ∑ j ∈ G.nbr L i, f i j z
    have atLeast : ∀ {A : Vertices} {v : ℕ} (q : v ∈ A) (p : ℕ → ℕ),
        p v ≤ ∑ u ∈ A, p u := by
      intro A v q p
      rw [← sum_erase_add _ _ q]
      omega
    have r : 1 ≤ F i := by
      simpa [F,f,zi,zj] using atLeast (show j ∈ G.nbr L i from mem_filter.mpr ⟨jl,ij⟩) (fun k => f i k z)
    have t : 1 ≤ F j := by
      simpa [F,f,zi,zj] using atLeast (show i ∈ G.nbr L j from mem_filter.mpr ⟨il,G.symm ij⟩) (fun k => f j k z)
    have a := atLeast (mem_erase.mpr ⟨(ne ij).symm,jl⟩) F
    change 2 ≤ ∑ u ∈ L, F u
    rw [← sum_erase_add _ _ il]
    omega
  calc
    10 = ∑ _ ∈ D, (2 : ℕ) := by simp [g.five]
    _ ≤ ∑ z ∈ D, ∑ i ∈ L, ∑ j ∈ G.nbr L i, f i j z := sum_compare lower
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_compare
      intro i m
      rw [sum_comm,card_eq_sum_ones]
      exact sum_compare (upper i m)

theorem linkEdges :
    ∃ e : ℕ, (e = 5 ∨ e = 6) ∧ (∑ i ∈ L, (G.nbr L i).card) = e + e ∧
      (L.filter (fun i => (G.nbr L i).card = 1)).card + (e + e) = 12 := by
  obtain ⟨e,h⟩ := G.degree_sum L
  have low := g.totalDuties
  have r : (L.filter (fun i => (G.nbr L i).card = 1)).card +
      (∑ i ∈ L, (G.nbr L i).card) = 12 := by
    rw [card_eq_sum_ones,sum_filter,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ L, (2 : ℕ) := by
        apply sum_congr rfl
        intro i m
        obtain ⟨p,q⟩ := g.linkDegree m
        split <;> omega
      _ = _ := by simp [g.six]
  exact ⟨e,by omega,h,by omega⟩

end SixLink
end A404254Lean.Graph
