import A404254Lean.RegularPath

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {T G : Graph} {s : Vertices} {k a b : ℕ} {x : ℕ → ℕ}

/-- The consecutive pairs, including the wrap-around pair, are exactly the edges. -/
structure CycleOrder (T : Graph) (s : Vertices) (k : ℕ) (x : ℕ → ℕ) : Prop where
  mem : ∀ i ≤ k, x i ∈ s
  inj : ∀ i ≤ k, ∀ j ≤ k, x i = x j → i = j
  allV : (range (k+1)).image x = s
  adj : ∀ i ≤ k, ∀ j ≤ k, T.adj (x i) (x j) ↔
    i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j = k) ∨ (i = k ∧ j = 0)

theorem SmallRegular.path_from (g : T.SmallRegular s) (u : a ∈ s) (v : b ∈ s)
    (ab : T.adj a b) (m : 1 ≤ k) (n : k+1 ≤ s.card) :
    ∃ x, T.Segment s x k ∧ x 0 = a ∧ x 1 = b := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases z : k = 0
    · subst k
      refine ⟨fun i => if i = 0 then a else b,⟨le_rfl,?_,?_,?_⟩,rfl,rfl⟩
      · intro i _
        split <;> assumption
      · intro i hi j hj t
        have := ne ab
        split at t <;> split at t <;> omega
      · intro i h
        rw [show i = 0 by omega]
        exact ab
    obtain ⟨x,p,r,t⟩ := ih (by omega) (by omega)
    obtain ⟨y,q,w⟩ := p.grow_seg g n
    exact ⟨y,q,(w 0 (by omega)).trans r,(w 1 (by omega)).trans t⟩

theorem Segment.toCycle (p : T.Segment s x k) (g : T.SmallRegular s) (n : s.card = k+1) :
    T.CycleOrder s k x := by
  have allV := eq_of_subset_of_card_le p.seg_sub (by rw [p.seg_size,n])
  obtain ⟨y,h,e,c⟩ := p.forward g
  rw [← allV] at h
  obtain ⟨j,d,rfl⟩ := mem_image.mp h
  obtain ⟨rfl,m⟩ := c j (Nat.le_of_lt_succ (mem_range.mp d)) rfl
  have u := p.step (k-1) (by omega)
  rw [Nat.sub_add_cancel p.pos] at u
  refine ⟨p.mem,p.inj,allV,?_⟩
  intro i hi j hj
  have eq : ∀ t ≤ k, x j = x t ↔ j = t :=
    fun t ht => ⟨p.inj _ hj _ ht,congrArg x⟩
  rw [← show x j ∈ T.nbr s (x i) ↔ T.adj (x i) (x j) by
    rw [nbr,mem_filter,and_iff_right (p.mem j hj)]]
  by_cases a : i = 0
  · subst i
    rw [g.pair_exact (p.mem 0 (by omega)) (p.mem 1 p.pos) (p.mem k le_rfl)
      (p.step 0 p.pos) (T.symm e) (fun t => absurd (p.inj _ p.pos _ le_rfl t) (by omega)),
      mem_insert,mem_singleton,eq 1 p.pos,eq k le_rfl]
    omega
  by_cases b : i = k
  · subst i
    rw [g.pair_exact (p.mem k le_rfl) (p.mem (k-1) (by omega)) (p.mem 0 (by omega))
      (T.symm u) e (fun t => absurd (p.inj _ (by omega) _ (by omega) t) (by omega)),
      mem_insert,mem_singleton,eq _ (by omega),eq _ (by omega)]
    omega
  rw [p.inside_pair g (by omega) (by omega),mem_insert,mem_singleton,
    eq _ (by omega),eq _ (by omega)]
  omega

theorem SmallRegular.cycle_from (g : T.SmallRegular s) (u : a ∈ s) (v : b ∈ s)
    (ab : T.adj a b) (m : 1 ≤ k) (n : s.card = k+1) :
    ∃ x, T.CycleOrder s k x ∧ x 0 = a ∧ x 1 = b := by
  obtain ⟨x,p,r,t⟩ := g.path_from u v ab m n.ge
  exact ⟨x,p.toCycle g n,r,t⟩

theorem SmallRegular.cycle_order (g : T.SmallRegular s) (m : 1 ≤ k) (n : s.card = k+1) :
    ∃ x, T.CycleOrder s k x := by
  obtain ⟨a,u⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨b,v,e,_⟩ := g.other_neighbor u a
  obtain ⟨x,p,_⟩ := g.cycle_from u v e m n
  exact ⟨x,p⟩

theorem complement_seven_cycle (f : G.free s 4) (h : G.hits s 5) (n : s.card = 7) :
    ∃ x, G.compl.CycleOrder s 6 x :=
  (seven_complement f h n).cycle_order (by decide) n

end A404254Lean.Graph
