import A404254Lean.CycleOrder

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {T G : Graph} {s A B : Vertices} {x : ℕ → ℕ}

def reflect7 (i : ℕ) := if i ≤ 1 then 1-i else 8-i

theorem reflect_spec {i : ℕ} (hi : i ≤ 6) :
    reflect7 i ≤ 6 ∧ reflect7 (reflect7 i) = i := by
  unfold reflect7
  split_ifs <;> omega

theorem CycleOrder.reflection (p : T.CycleOrder s 6 x) :
    T.CycleOrder s 6 (fun i => x (reflect7 i)) := by
  refine ⟨fun i h => p.mem _ (reflect_spec h).1,?_,?_,?_⟩
  · intro i hi j hj e
    have u := congrArg reflect7 (p.inj _ (reflect_spec hi).1 _ (reflect_spec hj).1 e)
    rwa [(reflect_spec hi).2,(reflect_spec hj).2] at u
  · rw [← p.allV]
    apply Subset.antisymm
    · intro y m
      obtain ⟨i,u,rfl⟩ := mem_image.mp m
      exact mem_image_of_mem _ (mem_range.mpr
        (Nat.lt_succ_of_le (reflect_spec (Nat.le_of_lt_succ (mem_range.mp u))).1))
    · intro y m
      obtain ⟨i,u,rfl⟩ := mem_image.mp m
      obtain ⟨h,e⟩ := reflect_spec (Nat.le_of_lt_succ (mem_range.mp u))
      exact mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le h),congrArg x e⟩
  · intro i hi j hj
    rw [p.adj _ (reflect_spec hi).1 _ (reflect_spec hj).1]
    unfold reflect7
    split_ifs <;> omega

theorem CycleOrder.original (p : G.compl.CycleOrder s 6 x) {i j : ℕ} (hi : i ≤ 6)
    (hj : j ≤ 6) : G.adj (x i) (x j) ↔
      i ≠ j ∧ i+1 ≠ j ∧ j+1 ≠ i ∧ ¬(i = 0 ∧ j = 6) ∧ ¬(i = 6 ∧ j = 0) := by
  have h := p.adj i hi j hj
  change (x i ≠ x j ∧ ¬G.adj (x i) (x j)) ↔ _ at h
  have e : x i = x j ↔ i = j := ⟨p.inj _ hi _ hj,congrArg x⟩
  have d := @ne G (x i) (x j)
  rw [Ne,e] at h d
  tauto

theorem CycleOrder.second_side (p : G.compl.CycleOrder s 6 x)
    (a : A = {x 0,x 1}) (b : B ⊆ s) (c : B.card = 2) (f : G.indep B)
    (d : Disjoint A B) :
    ∃ j, 2 ≤ j ∧ j ≤ 5 ∧ B = {x j,x (j+1)} := by
  have right : ∀ y ∈ B, ∃ i, 2 ≤ i ∧ i ≤ 6 ∧ y = x i := by
    intro y h
    have u := b h
    rw [← p.allV] at u
    obtain ⟨i,e,rfl⟩ := mem_image.mp u
    have r : x i ∉ A := fun z => disjoint_left.mp d z h
    rw [a,mem_insert,mem_singleton] at r
    have t := mem_range.mp e
    have z : i ≠ 0 := fun q => r (.inl (congrArg x q))
    have w : i ≠ 1 := fun q => r (.inr (congrArg x q))
    exact ⟨i,by omega,by omega,rfl⟩
  obtain ⟨u,v,e,r⟩ := card_eq_two.mp c
  have l : u ∈ B := by simp [r]
  have m : v ∈ B := by simp [r]
  obtain ⟨i,il,iu,rfl⟩ := right _ l
  obtain ⟨j,jl,ju,rfl⟩ := right _ m
  have h := (p.adj i iu j ju).mp ⟨e,f l m⟩
  by_cases z : i+1 = j
  · exact ⟨i,il,by omega,by rw [z,r]⟩
  exact ⟨j,jl,by omega,by rw [show j+1 = i by omega,r]; exact pair_comm ..⟩

theorem normalized_edges (g : G.compl.SmallRegular s) (n : s.card = 7)
    (a : A ⊆ s) (b : B ⊆ s) (u : A.card = 2) (v : B.card = 2)
    (f : G.indep A) (h : G.indep B) (d : Disjoint A B) :
    ∃ x, G.compl.CycleOrder s 6 x ∧ A = {x 0,x 1} ∧ (B = {x 2,x 3} ∨ B = {x 3,x 4}) := by
  obtain ⟨i,j,e,r⟩ := card_eq_two.mp u
  have l : i ∈ A := by simp [r]
  have m : j ∈ A := by simp [r]
  obtain ⟨x,p,rfl,rfl⟩ := g.cycle_from (a l) (a m) ⟨e,f l m⟩ (by decide : 1 ≤ 6) n
  obtain ⟨k,lo,hi,t⟩ := p.second_side r b v h d
  have rev : A = {x (reflect7 0),x (reflect7 1)} := r.trans (pair_comm ..)
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl|rfl|rfl|rfl
  · exact ⟨x,p,r,.inl t⟩
  · exact ⟨x,p,r,.inr t⟩
  · exact ⟨_,p.reflection,rev,.inr (t.trans (pair_comm ..))⟩
  · exact ⟨_,p.reflection,rev,.inl (t.trans (pair_comm ..))⟩

end A404254Lean.Graph
