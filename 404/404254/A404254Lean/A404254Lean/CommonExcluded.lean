import A404254Lean.Matching

/-! Count the edges from the matching to its complement in both directions. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {T G : Graph} {s D : Vertices} {v x : ℕ}

theorem outside_matching (a : T.alphaLE s 4) (n : s.card = 14) (hv : v ∈ s)
    (t : ¬T.tri (s.erase v)) (d : ∀ i ∈ T.nbr s v, (T.nbr (T.nbr s v) i).card = 1)
    (hx : x ∈ (s.erase v) \ T.nbr s v) :
    2 * ((T.nbr (T.nbr s v) x).card + 1) ≤ (T.nbr s v).card := by
  let A := T.nbr (T.nbr s v) x
  obtain ⟨i,hi,j,hj,ij,xi,xj⟩ := missed_pair a n hv t hx
  have sub : A ⊆ T.nbr s v := nbr_subset ..
  have ix : i ∉ A := fun e => xi (mem_filter.mp e).2
  have jx : j ∉ A := fun e => xj (mem_filter.mp e).2
  have iA : T.indep A :=
    indep_sub (filter_subset_filter _ (link_sub ..)) (indep_nbr t (mem_sdiff.mp hx).1)
  have h : T.indep (insert i A) := by
    apply indep_insert iA
    intro y hy iy
    have r := card_le_one.mp (d i hi).le j (mem_filter.mpr ⟨hj,ij⟩)
      y (mem_filter.mpr ⟨sub hy,iy⟩)
    exact jx (r.symm ▸ hy)
  have b := matching_half d (insert_subset hi sub) h
  rw [card_insert_of_notMem ix] at b
  exact b

theorem matching_cut (r : ∀ i ∈ s, (T.nbr s i).card = 4)
    (sub : D ⊆ s) (d : ∀ i ∈ D, (T.nbr D i).card = 1) :
    (∑ x ∈ s \ D, (T.nbr D x).card) = D.card * 3 := by
  have deg (i) (hi : i ∈ D) : (T.nbr (s \ D) i).card = 3 := by
    have eq : T.nbr (s \ D) i = T.nbr s i \ T.nbr D i := by
      ext j
      simp only [nbr,mem_filter,mem_sdiff]
      tauto
    rw [eq,card_sdiff_of_subset (show T.nbr D i ⊆ T.nbr s i from filter_subset_filter _ sub),r i (sub hi),d i hi]
  rw [cross_sum,sum_congr (s₂:=D) (g:=fun _ => 3) rfl deg,sum_const]
  rfl

theorem exclude_common (hf : G.free s 5) (h : G.hits s 6) (n : s.card = 14)
    (hv : v ∈ s) : G.compl.tri (s.erase v) := by
  by_contra t
  let T := G.compl
  let D := T.nbr s v
  let W := (s.erase v) \ D
  have d : ∀ i ∈ D, (T.nbr D i).card = 1 := fun _ hi => common_matching hf h n hv t hi
  obtain ⟨m,cm⟩ := degree_sum T D
  rw [sum_congr (s₂:=D) (g:=fun _ => 1) rfl d] at cm
  simp at cm
  have sub : D ⊆ s.erase v := link_sub ..
  have b : 4 ≤ D.card := fourteen_min hf h n.ge hv
  have cs : (s.erase v).card = 13 := by rw [card_erase_of_mem hv,n]
  have size := card_le_card sub
  have cw : W.card = 13 - 2*m := by
    unfold W
    rw [card_sdiff_of_subset sub,cs,cm,Nat.two_mul]
  have lim : (∑ i ∈ W, (T.nbr D i).card) ≤ W.card * (m-1) := by
    apply sum_bound
    intro i hi
    have z : 2 * ((T.nbr D i).card + 1) ≤ D.card :=
      outside_matching (compl_alpha hf) n hv t d hi
    omega
  have e : (∑ i ∈ W, (T.nbr D i).card) = D.card * 3 :=
    matching_cut (common_vertex_regular hf n hv t) sub d
  rw [e,cw] at lim
  exact matching_impossible (t:=m) (by omega) (by omega) (by omega)

end A404254Lean.Graph
