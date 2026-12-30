import A404254Lean.TwoRegular

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {T : Graph} {s : Vertices} {k : ℕ} {x : ℕ → ℕ}

/-- A path with k edges, including both endpoints. -/
structure Segment (T : Graph) (s : Vertices) (x : ℕ → ℕ) (k : ℕ) : Prop where
  pos : 1 ≤ k
  mem : ∀ i ≤ k, x i ∈ s
  inj : ∀ i ≤ k, ∀ j ≤ k, x i = x j → i = j
  step : ∀ i < k, T.adj (x i) (x (i+1))

namespace Segment
variable (p : T.Segment s x k)
include p

theorem seg_sub : (range (k+1)).image x ⊆ s := by
  intro v hv
  obtain ⟨i,h,rfl⟩ := mem_image.mp hv
  exact p.mem _ (Nat.le_of_lt_succ (mem_range.mp h))

theorem seg_size : ((range (k+1)).image x).card = k+1 := by
  rw [card_image_of_injOn,card_range]
  exact fun i hi j hj => p.inj i (Nat.le_of_lt_succ (mem_range.mp hi))
    j (Nat.le_of_lt_succ (mem_range.mp hj))

theorem inside_pair (g : T.SmallRegular s) {i : ℕ} (a : 0 < i) (b : i < k) :
    T.nbr s (x i) = {x (i-1),x (i+1)} := by
  have e := p.step (i-1) (by omega)
  rw [Nat.sub_add_cancel a] at e
  exact g.pair_exact (p.mem _ b.le) (p.mem _ (by omega)) (p.mem _ b)
    (T.symm e) (p.step i b) (fun h => absurd (p.inj _ (by omega) _ b h) (by omega))

theorem closes (g : T.SmallRegular s) (m : 2 ≤ k) (last : T.adj (x k) (x 0)) :
    k+1 = s.card := by
  have step := p.step (k-1) (by omega)
  rw [Nat.sub_add_cancel p.pos] at step
  have h : ∀ i ≤ k, x i ∈ (range (k+1)).image x := fun i u =>
    mem_image_of_mem _ (mem_range.mpr (by omega))
  have e := g.all_closed p.seg_sub ⟨_,h 0 (by omega)⟩
  suffices (range (k+1)).image x = s by rw [← this,p.seg_size]
  apply e
  intro v hv
  obtain ⟨i,u,rfl⟩ := mem_image.mp hv
  have l := mem_range.mp u
  by_cases a : i = 0
  · subst i
    rw [g.pair_exact (p.mem 0 (by omega)) (p.mem 1 p.pos) (p.mem k le_rfl)
      (p.step 0 p.pos) (T.symm last) (fun t => absurd (p.inj 1 p.pos k le_rfl t) (by omega))]
    exact insert_subset (h _ p.pos) (singleton_subset_iff.mpr (h _ le_rfl))
  by_cases b : i = k
  · subst i
    rw [g.pair_exact (p.mem k le_rfl) (p.mem (k-1) (by omega)) (p.mem 0 (by omega))
      (T.symm step) last (fun t => absurd (p.inj _ (by omega) _ (by omega) t) (by omega))]
    exact insert_subset (h _ (by omega)) (singleton_subset_iff.mpr (h _ (by omega)))
  rw [p.inside_pair g (by omega) (by omega)]
  exact insert_subset (h _ (by omega)) (singleton_subset_iff.mpr (h _ (by omega)))

theorem forward (g : T.SmallRegular s) :
    ∃ y ∈ s, T.adj (x k) y ∧ ∀ j ≤ k, y = x j → j = 0 ∧ 2 ≤ k := by
  obtain ⟨y,h,e,d⟩ := g.other_neighbor (p.mem k le_rfl) (x (k-1))
  refine ⟨y,h,e,?_⟩
  intro j b u
  subst y
  have a : j ≠ k := fun eq => ne e (congrArg x eq.symm)
  have r : j ≠ k-1 := fun eq => d (congrArg x eq)
  by_cases z : j = 0
  · exact ⟨z,by omega⟩
  have m : x k ∈ T.nbr s (x j) := mem_filter.mpr ⟨p.mem _ le_rfl,T.symm e⟩
  rw [p.inside_pair g (by omega) (by omega),mem_insert,mem_singleton] at m
  rcases m with m|m <;> have := p.inj _ le_rfl _ (by omega) m <;> omega

theorem grow_seg (g : T.SmallRegular s) (n : k+1 < s.card) :
    ∃ z, T.Segment s z (k+1) ∧ ∀ i ≤ k, z i = x i := by
  obtain ⟨y,h,e,t⟩ := p.forward g
  have d : ∀ j ≤ k, y ≠ x j := by
    intro j b u
    obtain ⟨rfl,m⟩ := t j b u
    subst y
    exact n.ne (p.closes g m e)
  let z : ℕ → ℕ := fun i => if i ≤ k then x i else y
  have old : ∀ i ≤ k, z i = x i := fun i a => if_pos a
  have fresh : z (k+1) = y := if_neg (by omega)
  refine ⟨z,⟨by omega,?_,?_,?_⟩,old⟩
  · intro i a
    by_cases b : i ≤ k
    · rw [old i b]; exact p.mem i b
    · rw [show i = k+1 by omega,fresh]; exact h
  · intro i a j b eq
    by_cases u : i ≤ k <;> by_cases v : j ≤ k
    · rw [old i u,old j v] at eq
      exact p.inj i u j v eq
    · rw [old i u,show j = k+1 by omega,fresh] at eq
      exact False.elim (d i u eq.symm)
    · rw [old j v,show i = k+1 by omega,fresh] at eq
      exact False.elim (d j v eq)
    · omega
  · intro i a
    by_cases b : i < k
    · rw [old i b.le,old _ b]; exact p.step i b
    · rw [show i = k by omega,old _ le_rfl,fresh]; exact e

end Segment
end A404254Lean.Graph
