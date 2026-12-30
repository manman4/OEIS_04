import A404254Lean.Bridges

/-! Count the possible inner vertices when a triangle-free set contains
one or two outside vertices. -/
namespace A404254Lean.Seventeen
open Finset Graph
variable {X Y : Vertices} {x y : ℕ}

theorem hole_test : ∀ x : Fin 5, ∀ i j : Fin 12,
    i.val ∈ holes (12+x.val) → j.val ∈ holes (12+x.val) → i ≠ j → edge i j = true := by
  decide +kernel

theorem hole_overlap : ∀ x y : Fin 5, x ≠ y →
    (holes (12+x.val) ∩ holes (12+y.val)).card ≤ 1 := by
  decide +kernel

theorem hole_sub (hx : x ∈ extra) : holes x ⊆ base := by
  rw [extra_eq] at hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> decide

theorem index5 (hx : x ∈ extra) : ∃ i : Fin 5, x = 12+i.val := by
  simp only [extra,top,base,mem_sdiff,mem_range] at hx
  exact ⟨⟨x-12,by omega⟩,by dsimp; omega⟩

theorem holes_clique (hx : x ∈ extra) : H.clique (holes x) := by
  intro i hi j hj n
  let a : Fin 12 := ⟨i,mem_range.mp (hole_sub hx hi)⟩
  let b : Fin 12 := ⟨j,mem_range.mp (hole_sub hx hj)⟩
  obtain ⟨z,e⟩ := index5 hx
  rw [e] at hi hj
  exact hole_test z a b hi hj (fun f => n (congrArg Fin.val f))

structure Parts (X Y : Vertices) : Prop where
  inside : X ⊆ base
  outside : Y ⊆ extra
  noTri : ¬H.tri (X ∪ Y)

namespace Parts
theorem thin (p : Parts X Y) : ¬H.tri X := fun e => p.noTri (tri_mono subset_union_left e)

theorem inner_six (p : Parts X Y) : X.card ≤ 6 :=
  (card_le_b p.inside (reduced p.thin)).trans ico_bound

theorem remaining (p : Parts X Y) (hx : x ∈ Y) : H.indep (X \ holes x) := by
  intro a ha b hb e
  obtain ⟨ax,ao⟩ := mem_sdiff.mp ha
  obtain ⟨bx,bo⟩ := mem_sdiff.mp hb
  exact p.noTri ⟨x,mem_union_right _ hx,a,mem_union_left _ ax,b,mem_union_left _ bx,
    (between (p.outside hx) (p.inside ax)).mpr ao,
    (between (p.outside hx) (p.inside bx)).mpr bo,e⟩

theorem universal (p : Parts X Y) (h : 16 ∈ Y) : H.indep X := by
  simpa [holes] using p.remaining h

theorem universal_three (p : Parts X Y) (h : 16 ∈ Y) : X.card ≤ 3 :=
  base_ind _ p.inside (p.universal h)

theorem hole_two (p : Parts X Y) (hx : x ∈ Y) : (X ∩ holes x).card ≤ 2 := by
  by_contra! n
  exact p.thin (tri_mono inter_subset_left (clique_tri
    (clique_sub inter_subset_right (holes_clique (p.outside hx))) n))

theorem outside_three (p : Parts X Y) (hx : x ∈ Y) : (X \ holes x).card ≤ 3 :=
  base_ind _ (Subset.trans sdiff_subset p.inside) (p.remaining hx)

theorem one_bound (p : Parts X Y) (hx : x ∈ Y) : X.card ≤ 5 := by
  have := p.outside_three hx
  have := p.hole_two hx
  have := card_sdiff_add_card_inter X (holes x)
  omega

theorem restrict_pair (p : Parts X Y) (hx : x ∈ Y) (hy : y ∈ Y) (e : H.adj x y) :
    X ⊆ holes x ∪ holes y := by
  intro i hi
  by_contra m
  obtain ⟨a,b⟩ := not_or.mp (mt mem_union.mpr m)
  exact p.noTri ⟨x,mem_union_right _ hx,y,mem_union_right _ hy,i,mem_union_left _ hi,e,
    (between (p.outside hx) (p.inside hi)).mpr a,(between (p.outside hy) (p.inside hi)).mpr b⟩

theorem pair_count (p : Parts X Y) (hx : x ∈ Y) (hy : y ∈ Y) (e : H.adj x y) :
    X.card ≤ (X ∩ holes x).card + (X ∩ holes y).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  rcases mem_union.mp (p.restrict_pair hx hy e hi) with a|a
  · exact mem_union_left _ (mem_inter.mpr ⟨hi,a⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨hi,a⟩)

theorem pair_bound (p : Parts X Y) (hx : x ∈ Y) (hy : y ∈ Y) (e : H.adj x y) : X.card ≤ 4 :=
  (p.pair_count hx hy e).trans (Nat.add_le_add (p.hole_two hx) (p.hole_two hy))

end Parts
end A404254Lean.Seventeen
