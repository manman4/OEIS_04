import A401266Lean.JointCover

/-! Distinct pairs of reached groups give a four-point cover. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

theorem two_of_three {K L M : Family} (hk : K.card = 3)
    (hl : L ⊆ K) (hm : M ⊆ K) (h1 : L.card = 2) (h2 : M.card = 2) (ne : L ≠ M) :
    ∃ A B C, K = {A,B,C} ∧ L = {A,B} ∧ M = {A,C} := by
  have hi : (L ∩ M).card = 1 := by
    have := card_le_card (union_subset hl hm)
    have := card_union_add_card_inter L M
    have lt : (L ∩ M).card < 2 := by
      by_contra! ha
      have el := eq_of_subset_of_card_le (inter_subset_left (s₁:=L) (s₂:=M)) (h1.le.trans ha)
      have em := eq_of_subset_of_card_le (inter_subset_right (s₁:=L) (s₂:=M)) (h2.le.trans ha)
      exact ne (el.symm.trans em)
    omega
  obtain ⟨A,he⟩ := card_eq_one.mp hi
  obtain ⟨al,am⟩ := mem_inter.mp (show A ∈ L ∩ M by rw [he]; simp)
  obtain ⟨B,hb⟩ := card_eq_one.mp (show (L.erase A).card = 1 by
    rw [card_erase_of_mem al,h1])
  obtain ⟨C,hc⟩ := card_eq_one.mp (show (M.erase A).card = 1 by
    rw [card_erase_of_mem am,h2])
  have el : L = {A,B} := by rw [← insert_erase al,hb]
  have em : M = {A,C} := by rw [← insert_erase am,hc]
  have ek : L ∪ M = K := eq_of_subset_of_card_le (union_subset hl hm) (by
    have := card_union_add_card_inter L M
    omega)
  refine ⟨A,B,C,?_,el,em⟩
  rw [← ek,el,em]
  ext t
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

theorem ThreeGroups.joint_cover {S : Points} {K R P : Family}
    (g : ThreeGroups S K R) (j : ThreeGroups S K P) (hs : S.card = 10)
    (he : (reached K R).card = 2) (hf : (reached K P).card = 2)
    (ne : reached K R ≠ reached K P) :
    ∃ D : Points, D.card ≤ 4 ∧ Covers K D ∧ Covers R D ∧ Covers P D := by
  obtain ⟨A,B,C,ek,er,ep⟩ := two_of_three g.size (fun _ ht => (mem_reached.mp ht).1)
    (fun _ ht => (mem_reached.mp ht).1) he hf ne
  have ha : A ∈ K := by rw [ek]; simp
  have hb : B ∈ K := by rw [ek]; simp
  have hc : C ∈ K := by rw [ek]; simp
  have ho : (S \ K.biUnion id).card = 1 := by
    have sub : K.biUnion id ⊆ S := by
      intro z hz
      obtain ⟨t,ht,hm⟩ := mem_biUnion.mp hz
      exact g.sys.inside _ ht hm
    rw [card_sdiff_of_subset sub,card_biUnion g.sep,sum_const_nat
      (f:=fun t : Points => (id t).card) (m:=3) (fun t ht => g.sys.triple t ht),g.size,hs]
  obtain ⟨o,ho⟩ := card_eq_one.mp ho
  obtain ⟨a,aa,b,⟨c,cb,cr⟩,⟨d,dc,dp⟩⟩ := (g.shape ho ha hb er).joint (j.shape ho ha hc ep)
  refine ⟨{a,b,c,d},?_,?_,?_,?_⟩
  · have := card_insert_le a {b,c,d}
    have := card_insert_le b {c,d}
    have hcd := card_insert_le c {d}
    rw [card_singleton] at hcd
    omega
  · rw [ek]
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact ⟨a,aa,by simp⟩
    · exact ⟨c,cb,by simp⟩
    · exact ⟨d,dc,by simp⟩
  · intro t ht
    obtain ⟨z,hz,hm⟩ := cr t ht
    exact ⟨z,hz,by simp only [mem_insert,mem_singleton] at hm ⊢; tauto⟩
  · intro t ht
    obtain ⟨z,hz,hm⟩ := dp t ht
    exact ⟨z,hz,by simp only [mem_insert,mem_singleton] at hm ⊢; tauto⟩

end A401266Lean
