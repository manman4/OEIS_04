import A404254Lean.Holes

namespace A404254Lean.Seventeen
open Finset Graph
variable {X Y : Vertices} {x y z a : ℕ}

theorem intersection_small (hx : x ∈ extra) (hy : y ∈ extra) (n : x ≠ y) :
    (holes x ∩ holes y).card ≤ 1 := by
  obtain ⟨i,rfl⟩ := index5 hx
  obtain ⟨j,rfl⟩ := index5 hy
  exact hole_overlap i j (by rintro rfl; contradiction)

theorem one_point {s : Vertices} (c : H.clique s) (i : H.indep s) :
    s.card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra e
  exact i ha hb (c ha hb e)

namespace Parts

theorem disjoint_bound (p : Parts X Y) (hx : x ∈ Y) (hy : y ∈ Y)
    (dis : ∀ r ∈ X, r ∈ holes x → r ∉ holes y) : (X ∩ holes x).card ≤ 1 := by
  apply one_point (clique_sub inter_subset_right (holes_clique (p.outside hx)))
  apply indep_sub _ (p.remaining hy)
  intro r hr
  obtain ⟨h,m⟩ := mem_inter.mp hr
  exact mem_sdiff.mpr ⟨h,dis r h m⟩

theorem two_bound (p : Parts X Y) (hx : x ∈ Y) (hy : y ∈ Y) (n : x ≠ y) : X.card ≤ 4 := by
  by_cases r : ∃ i ∈ X, i ∈ holes x ∧ i ∈ holes y
  · obtain ⟨i,hi,ix,iy⟩ := r
    have small := intersection_small (p.outside hx) (p.outside hy) n
    have adj (v : ℕ) (hv : v ∈ X.erase i) (t : v ∈ holes x ∨ v ∈ holes y) : H.adj i v := by
      rcases t with e|e
      · exact holes_clique (p.outside hx) ix e (mem_erase.mp hv).1.symm
      · exact holes_clique (p.outside hy) iy e (mem_erase.mp hv).1.symm
    have cross {v w : ℕ} (hv : v ∈ X.erase i) (hw : w ∈ X.erase i)
        (e : H.adj v w) : v ∈ holes x ∨ v ∈ holes y := by
      by_contra! t
      have wx : w ∈ holes x := by
        by_contra b
        exact p.remaining hx (mem_sdiff.mpr ⟨mem_of_mem_erase hv,t.1⟩)
          (mem_sdiff.mpr ⟨mem_of_mem_erase hw,b⟩) e
      have wy : w ∈ holes y := by
        by_contra b
        exact p.remaining hy (mem_sdiff.mpr ⟨mem_of_mem_erase hv,t.2⟩)
          (mem_sdiff.mpr ⟨mem_of_mem_erase hw,b⟩) e
      exact (mem_erase.mp hw).1 (card_le_one.mp small _ (mem_inter.mpr ⟨wx,wy⟩)
        _ (mem_inter.mpr ⟨ix,iy⟩))
    have j : H.indep (X.erase i) := by
      intro v hv w hw e
      exact p.thin ⟨i,hi,v,mem_of_mem_erase hv,w,mem_of_mem_erase hw,
        adj v hv (cross hv hw e),adj w hw (cross hw hv (H.symm e)),e⟩
    have d := base_ind _ (Subset.trans (erase_subset ..) p.inside) j
    have := card_erase_add_one hi
    omega
  push Not at r
  have b := p.disjoint_bound hx hy r
  have l := p.outside_three hx
  have := card_sdiff_add_card_inter X (holes x)
  omega

theorem four_with_last (p : Parts X Y) (h : 16 ∈ Y) (hx : x ∈ Y) (hy : y ∈ Y)
    (e : H.adj x y) : X.card ≤ 2 := by
  have k (i) (hi : i ∈ Y) : (X ∩ holes i).card ≤ 1 :=
    one_point (clique_sub inter_subset_right (holes_clique (p.outside hi)))
      (indep_sub inter_subset_left (p.universal h))
  exact (p.pair_count hx hy e).trans (Nat.add_le_add (k x hx) (k y hy))

end Parts

theorem last_pair {Y : Vertices} (sub : Y ⊆ extra) (b : 3 ≤ (Y.erase 16).card) :
    ∃ a, (a = 12 ∨ a = 14) ∧ a ∈ Y ∧ a+1 ∈ Y := by
  by_contra! r
  have k (a) (ha : a = 12 ∨ a = 14) : (Y.erase 16 ∩ {a,a+1}).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    simp only [mem_inter,mem_erase,mem_insert,mem_singleton] at hu hv
    have := r a ha
    grind
  have incl : Y.erase 16 ⊆ (Y.erase 16 ∩ {12,13}) ∪ (Y.erase 16 ∩ {14,15}) := by
    intro i hi
    have z := sub (mem_of_mem_erase hi)
    have e := (mem_erase.mp hi).1
    rw [extra_eq] at z
    simp only [mem_insert,mem_singleton] at z
    simp only [mem_union,mem_inter,hi,true_and,mem_insert,mem_singleton]
    omega
  have z := (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add (k 12 (.inl rfl)) (k 14 (.inr rfl))))
  omega

theorem sees_side (h : a = 12 ∨ a = 14) (hz : z ∈ extra) (l : z ≠ a) (r : z ≠ a+1) :
    Disjoint (holes a) (holes z) ∨ Disjoint (holes (a+1)) (holes z) := by
  rw [extra_eq] at hz
  simp only [mem_insert,mem_singleton] at hz
  rcases h with rfl|rfl <;> rcases hz with rfl|rfl|rfl|rfl|rfl <;>
    first | contradiction | decide

theorem matched (e : a = 12 ∨ a = 14) : H.adj a (a+1) := by
  rcases e with rfl|rfl <;> change edge _ _ = true <;> decide

end A404254Lean.Seventeen
