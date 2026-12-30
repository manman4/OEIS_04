import A404254Lean.Outside

namespace A404254Lean.Seventeen
open Finset Graph
variable {X Y : Vertices}

theorem Parts.three_bound (p : Parts X Y) (c : 3 ≤ Y.card) : X.card ≤ 3 := by
  by_cases w : 16 ∈ Y
  · exact p.universal_three w
  obtain ⟨a,ha,hx,hy⟩ := last_pair p.outside (by rw [erase_eq_of_notMem w]; exact c)
  have sb : ({a,a+1} : Vertices) ⊆ Y := by simp [insert_subset_iff,hx,hy]
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Y \ {a,a+1}).card by
    rw [card_sdiff_of_subset sb,show ({a,a+1} : Vertices).card = 2 by simp]; omega)
  obtain ⟨zy,out⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at out
  have d := p.pair_count hx hy (matched ha)
  rcases sees_side ha (p.outside zy) out.1 out.2 with l|r
  · have b := p.disjoint_bound hx zy (fun _ _ e => disjoint_left.mp l e)
    have := p.hole_two hy
    omega
  · have b := p.disjoint_bound hy zy (fun _ _ e => disjoint_left.mp r e)
    have := p.hole_two hx
    omega

theorem all_four (sub : Y ⊆ extra) (b : 4 ≤ (Y.erase 16).card) :
    12 ∈ Y ∧ 13 ∈ Y ∧ 14 ∈ Y ∧ 15 ∈ Y := by
  have incl : Y.erase 16 ⊆ {12,13,14,15} := by
    intro i hi
    obtain ⟨e,h⟩ := mem_erase.mp hi
    have d := sub h
    rw [extra_eq] at d
    simp only [mem_insert,mem_singleton] at d ⊢
    omega
  have eq := eq_of_subset_of_card_le incl (le_trans (by decide) b)
  have t : ({12,13,14,15} : Vertices) ⊆ Y := eq ▸ erase_subset 16 Y
  exact ⟨t (by simp),t (by simp),t (by simp),t (by simp)⟩

theorem Parts.only_poles (p : Parts X Y) (b : 4 ≤ (Y.erase 16).card) : X ⊆ {10,11} := by
  obtain ⟨a,d,e,f⟩ := all_four p.outside b
  have r := p.restrict_pair a d (matched (.inl rfl))
  have s := p.restrict_pair e f (matched (.inr rfl))
  have sub : (holes 12 ∪ holes 13) ∩ (holes 14 ∪ holes 15) ⊆ ({10,11} : Vertices) := by decide
  exact fun _ hi => sub (mem_inter.mpr ⟨r hi,s hi⟩)

theorem Parts.four_bound (p : Parts X Y) (b : 4 ≤ Y.card) : X.card ≤ 2 := by
  by_cases h : 16 ∈ Y
  · obtain ⟨a,ha,hx,hy⟩ := last_pair p.outside (by rw [card_erase_of_mem h]; omega)
    exact p.four_with_last h hx hy (matched ha)
  exact (card_le_card (p.only_poles (by rw [erase_eq_of_notMem h]; exact b))).trans (by decide)

theorem Parts.five_bound (p : Parts X Y) (b : 5 ≤ Y.card) : X.card ≤ 1 := by
  have e := eq_of_subset_of_card_le p.outside (le_trans (by rw [extra_eq]; decide) b)
  have h : 16 ∈ Y := by rw [e,extra_eq]; simp
  have sb := p.only_poles (by rw [card_erase_of_mem h]; omega)
  have pq : H.adj 10 11 := by change edge 10 11 = true; decide
  apply one_point _ (p.universal h)
  intro i hi j hj ij
  have a := sb hi
  have d := sb hj
  have := H.symm pq
  simp only [mem_insert,mem_singleton] at a d
  grind

theorem Parts.total (p : Parts X Y) : X.card + Y.card ≤ 6 := by
  have b := card_le_card p.outside
  rw [extra_eq,show ({12,13,14,15,16} : Vertices).card = 5 by decide] at b
  by_cases c : 5 ≤ Y.card
  · have := p.five_bound c; omega
  by_cases d : 4 ≤ Y.card
  · have := p.four_bound d; omega
  by_cases e : 3 ≤ Y.card
  · have := p.three_bound e; omega
  by_cases f : Y.card = 2
  · obtain ⟨x,y,n,eq⟩ := card_eq_two.mp f
    have := p.two_bound (show x ∈ Y by simp [eq]) (show y ∈ Y by simp [eq]) n
    omega
  by_cases l : 0 < Y.card
  · obtain ⟨i,hi⟩ := card_pos.mp l
    have := p.one_bound hi
    omega
  have := p.inner_six
  omega

theorem build17_bound : H.b top ≤ 6 := by
  apply b_le_iff.mpr
  intro u sub t
  obtain ⟨sb,c⟩ := split_top sub
  have p : Parts (u ∩ base) (u \ base) :=
    ⟨inter_subset_right,sb,fun e => t (tri_mono (union_subset inter_subset_left sdiff_subset) e)⟩
  exact c ▸ p.total

end A404254Lean.Seventeen

namespace A404254Lean
open Finset Seventeen

theorem upper_seventeen : F 17 ≤ 6 :=
  F_upper (card_range 17) build17_free build17_bound

theorem first_seventeen :
    ((List.range 17).map fun i => F (i+1)) =
      [1,2,2,2,3,4,4,4,4,5,5,5,5,6,6,6,6] := by
  change ((List.range 14).map fun i => F (i+1)) ++ [F 15,F 16,F 17] = _
  rw [first_fourteen,fourteen_to_seventeen upper_seventeen (n:=15) (by decide) (by decide),
    fourteen_to_seventeen upper_seventeen (n:=16) (by decide) (by decide),
    fourteen_to_seventeen upper_seventeen (n:=17) (by decide) (by decide)]
  rfl

end A404254Lean
