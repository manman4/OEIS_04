import A401266Lean.Cubic

/-! Fix two rows and a point y. Its two partners cannot be paired in
either fixed row, and at most one of the other two rows pairs them.
Choose a third row that leaves this pair free. -/

namespace A401266Lean.StarCut
open Finset

variable {V T : Points} {H : Family} {x y q : ℕ}
variable (h : StarCut V H x T)
include h

theorem partner (hq : q ∈ insert x T) (hy : y ∈ V \ insert x T) :
    ∃ a ∈ V \ insert x T, a ≠ y ∧ ({a,y} : Points) ∈ row H (V \ insert x T) q := by
  have he := h.perfect hq hy
  unfold degree at he
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.zero_lt_of_lt he.ge)
  obtain ⟨hp,hyp⟩ := mem_filter.mp hp
  obtain ⟨hs,hc,_⟩ := mem_row.mp hp
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp hc
  simp only [mem_insert,mem_singleton] at hyp
  rcases hyp with rfl|rfl
  · exact ⟨b,hs (by simp),ab.symm,by rwa [show ({b,y} : Points) = {y,b} by ext; simp [or_comm]]⟩
  · exact ⟨a,hs (by simp),ab,hp⟩

theorem choice :
    ∃ Q ⊆ insert x T, x ∈ Q ∧ Q.card = 3 ∧
      ∃ W ⊆ V \ insert x T, W.card = 4 ∧ Free (Q.biUnion (row H (V \ insert x T))) W := by
  let S := V \ insert x T
  let R := row H S
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < S.card by rw [show S.card = 12 from h.twelve]; decide)
  obtain ⟨i,j,k,ij,ik,jk,ht⟩ := card_eq_three.mp (h.bad.sys.triple _ h.block)
  have xi : x ≠ i := by have := h.outside; rw [ht] at this; simp at this; tauto
  have xj : x ≠ j := by have := h.outside; rw [ht] at this; simp at this; tauto
  have xk : x ≠ k := by have := h.outside; rw [ht] at this; simp at this; tauto
  have hx := mem_insert_self x T
  have hi : i ∈ insert x T := by rw [ht]; simp
  have hj : j ∈ insert x T := by rw [ht]; simp
  have hk : k ∈ insert x T := by rw [ht]; simp
  obtain ⟨a,ha,ay,pa⟩ := h.partner hx hy
  obtain ⟨b,hb,by',pb⟩ := h.partner hi hy
  have ab : a ≠ b := by
    rintro rfl
    exact disjoint_left.mp (h.row_family Subset.rfl hx hi xi) pa pb
  let p : Points := {a,b}
  have missing (q : ℕ) (hq : q ∈ insert x T) {u : ℕ} (hu : u ∈ p)
      (hr : ({u,y} : Points) ∈ R q) : p ∉ R q := by
    intro hp
    have ne : p ≠ {u,y} := by
      intro he
      have : y ∈ p := by rw [he]; simp
      simp [p,ay.symm,by'.symm] at this
    have hn : q ∉ S := fun eh => (mem_sdiff.mp eh).2 hq
    exact disjoint_left.mp (h.bad.sys.row_matching hn hp hr ne) hu (mem_insert_self _ _)
  have m0 := missing x hx (u:=a) (by simp [p]) pa
  have m1 := missing i hi (u:=b) (by simp [p]) pb
  obtain ⟨z,hz,xz,iz,m2⟩ : ∃ z ∈ insert x T, x ≠ z ∧ i ≠ z ∧ p ∉ R z := by
    by_cases hm : p ∈ R j
    · exact ⟨k,hk,xk,ik,fun hp => disjoint_left.mp (h.row_family Subset.rfl hj hk jk) hm hp⟩
    · exact ⟨j,hj,xj,ij,hm⟩
  let Q : Points := {x,i,z}
  have sub : Q ⊆ insert x T := insert_subset hx (insert_subset hi (singleton_subset_iff.mpr hz))
  have n : Q.card = 3 := card_eq_three.mpr ⟨_,_,_,xi,xz,iz,rfl⟩
  let G := Q.biUnion R
  have hg : G ⊆ S.powersetCard 2 := by
    intro e he
    obtain ⟨q,_,hr⟩ := mem_biUnion.mp he
    exact (mem_filter.mp hr).1
  have miss : p ∉ G := by
    intro hp
    obtain ⟨q,hq,hr⟩ := mem_biUnion.mp hp
    simp only [Q,mem_insert,mem_singleton] at hq
    rcases hq with hq|hq|hq <;> subst q <;> contradiction
  refine ⟨Q,sub,by simp [Q],n,Graph.free_four hg h.twelve
    (fun _ hu => (h.regular sub hu).trans n) ha hb ab (x:=y) ?_ ?_ miss⟩
  · exact Graph.mem_adj.mpr ⟨⟨ay.symm,hy⟩,mem_biUnion.mpr ⟨x,by simp [Q],pa⟩⟩
  · exact Graph.mem_adj.mpr ⟨⟨by'.symm,hy⟩,mem_biUnion.mpr ⟨i,by simp [Q],pb⟩⟩

end A401266Lean.StarCut
