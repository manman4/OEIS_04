import A403114Lean.UpperBounds
import A403114Lean.SubsetDP

namespace A403114

attribute [local instance] Classical.propDecidable

theorem homogeneous_pair {V : Type*} (G : SimpleGraph V) (v w : V) :
    Homogeneous G ({v,w} : Set V) := by
  by_cases h : G.Adj v w
  · left
    intro x hx y hy hne
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact False.elim (hne rfl)
    · simp only [Set.mem_singleton_iff] at hy
      subst y
      exact h
    · simp only [Set.mem_singleton_iff] at hx
      subst x
      exact G.symm h
    · simp only [Set.mem_singleton_iff] at hx hy
      exact False.elim (hne (hx.trans hy.symm))
  · right
    intro x hx y hy hne hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hne rfl
    · simp only [Set.mem_singleton_iff] at hy
      subst y
      exact h hxy
    · simp only [Set.mem_singleton_iff] at hx
      subst x
      exact h (G.symm hxy)
    · simp only [Set.mem_singleton_iff] at hx hy
      exact hne (hx.trans hy.symm)

theorem a_add_two_le (n : ℕ) : a (n+2) ≤ a n+1 := by
  have h := a_le_of_homogeneous_size (n := n+2) (r := 2) (fun G => ?_)
  · simpa using h
  · let v : Fin (n+2) := ⟨0, by omega⟩
    let w : Fin (n+2) := ⟨1, by omega⟩
    have hne : v ≠ w := by simp [v,w]
    exact ⟨{v,w}, by simp [hne], by simpa using homogeneous_pair G v w⟩

theorem a_zero : a 0 = 0 := Nat.eq_zero_of_le_zero (a_le_order 0)

theorem a_one : a 1 = 1 := by
  apply Nat.le_antisymm (a_le_order 1)
  have h := cochromaticNumber_pos (⊥ : SimpleGraph (Fin 1)) 0
  have := cochromaticNumber_le_a (⊥ : SimpleGraph (Fin 1))
  omega

theorem a_two : a 2 = 1 := by
  have hl := a_mono (by decide : 1 ≤ 2)
  have hu : a 2 ≤ a 0 + 1 := by simpa using a_add_two_le 0
  rw [a_one] at hl
  rw [a_zero] at hu
  omega

theorem colorable_one_iff {V : Type*} (G : SimpleGraph V) :
    Colorable G 1 ↔ Homogeneous G Set.univ := by
  constructor
  · rintro ⟨c,hc⟩
    have he : {v | c v = 0} = (Set.univ : Set V) := by
      ext v
      simp [Subsingleton.elim (c v) 0]
    simpa only [he] using hc 0
  · intro h
    exact ⟨fun _ => 0, fun _ => homogeneous_mono h (Set.subset_univ _)⟩

def oneEdgeGraph : SimpleGraph (Fin 3) where
  Adj v w := (v=0 ∧ w=1) ∨ (v=1 ∧ w=0)
  symm _ _ h := h.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
  loopless v := by
    rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
    · have := h₁.symm.trans h₂
      norm_num at this
    · have := h₂.symm.trans h₁
      norm_num at this

theorem oneEdgeGraph_not_homogeneous : ¬Homogeneous oneEdgeGraph Set.univ := by
  rintro (h | h)
  · have hh := h (Set.mem_univ (0 : Fin 3)) (Set.mem_univ (2 : Fin 3)) (by decide)
    simp [oneEdgeGraph] at hh
  · have hh := h (Set.mem_univ (0 : Fin 3)) (Set.mem_univ (1 : Fin 3)) (by decide)
    apply hh
    exact Or.inl ⟨rfl,rfl⟩

theorem two_le_a_three : 2 ≤ a 3 := by
  have hp := cochromaticNumber_pos oneEdgeGraph 0
  have hnot : cochromaticNumber oneEdgeGraph ≠ 1 := by
    intro he
    have hc := colorable_cochromaticNumber oneEdgeGraph
    rw [he] at hc
    exact oneEdgeGraph_not_homogeneous ((colorable_one_iff _).mp hc)
  have := cochromaticNumber_le_a oneEdgeGraph
  omega

theorem a_three : a 3 = 2 := by
  have h : a 3 ≤ a 1 + 1 := by simpa using a_add_two_le 1
  rw [a_one] at h
  have := two_le_a_three
  omega

theorem a_four : a 4 = 2 := by
  have h : a 4 ≤ a 2 + 1 := by simpa using a_add_two_le 2
  rw [a_two] at h
  have hl := a_mono (by decide : 3 ≤ 4)
  rw [a_three] at hl
  omega

end A403114
