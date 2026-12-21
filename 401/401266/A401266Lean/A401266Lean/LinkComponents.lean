import A401266Lean.SideSum

/-! Connected components via cuts. A nonempty closed point set is a component when every proper nonempty part is crossed by an edge. Growing such a part costs at least one edge per new point. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LinkComponents
variable {E M N : Family} {C A W : Points} {a b c d : ℕ}

def Closed (E : Family) (C : Points) :=
  ∀ p ∈ E, ∀ i ∈ p, i ∈ C → p ⊆ C

structure Component (V : Points) (E : Family) (C : Points) : Prop where
  sub : C ⊆ V
  nonempty : C.Nonempty
  closed : Closed E C
  cut : ∀ A ⊆ C, A.Nonempty → A ≠ C →
    ∃ p ∈ restrict E C, (p ∩ A).Nonempty ∧ ¬p ⊆ A

theorem exists_component (sub : ∀ p ∈ E, p ⊆ V) (hx : x ∈ V) :
    ∃ C, Component V E C ∧ x ∈ C := by
  classical
  let L := V.powerset.filter fun A => x ∈ A ∧ Closed E A
  have mem : V ∈ L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hx,
    fun p hp _ _ _ => sub p hp⟩
  obtain ⟨C,hc,least⟩ := exists_min_image L card ⟨V,mem⟩
  obtain ⟨cv,xc,closed⟩ := mem_filter.mp hc
  have cv := mem_powerset.mp cv
  refine ⟨C,⟨cv,⟨x,xc⟩,closed,?_⟩,xc⟩
  intro A ac pos ne
  by_contra! no
  have close : Closed E A := by
    intro p hp i ip ia
    have meet : (p ∩ A).Nonempty := ⟨i,mem_inter.mpr ⟨ip,ia⟩⟩
    exact no p (mem_restrict.mpr ⟨hp,closed p hp i ip (ac ia)⟩) meet
  by_cases h : x ∈ A
  · exact ne (eq_of_subset_of_card_le ac (least A
      (mem_filter.mpr ⟨mem_powerset.mpr (ac.trans cv),h,close⟩)))
  · have other : Closed E (C \ A) := by
      intro p hp i ip hi j jp
      exact mem_sdiff.mpr ⟨closed p hp i ip (mem_sdiff.mp hi).1 jp,
        fun ja => (mem_sdiff.mp hi).2 (close p hp j jp ja ip)⟩
    have le := least (C \ A) (mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans cv),
      mem_sdiff.mpr ⟨xc,h⟩,other⟩)
    rw [card_sdiff_of_subset ac] at le
    have := card_pos.mpr pos
    have := card_le_card ac
    omega

theorem Component.contained (c : Component V E C) (m : Closed E A)
    (hx : x ∈ C) (ha : x ∈ A) : C ⊆ A := by
  by_contra no
  obtain ⟨p,hp,⟨i,hi⟩,miss⟩ := c.cut (C ∩ A) inter_subset_left
    ⟨x,mem_inter.mpr ⟨hx,ha⟩⟩ (mt inter_eq_left.mp no)
  exact miss (subset_inter (mem_restrict.mp hp).2
    (m p (mem_restrict.mp hp).1 i (mem_inter.mp hi).1 (mem_inter.mp (mem_inter.mp hi).2).2))

theorem Component.bound (c : Component V E C) (pairs : ∀ p ∈ E, p.card = 2) :
    C.card ≤ (restrict E C).card + 1 := by
  have grow (n : ℕ) (A : Points) (ac : A ⊆ C) (pos : A.Nonempty) (room : C.card ≤ A.card + n) :
      C.card + (restrict E A).card ≤ (restrict E C).card + A.card := by
    induction n generalizing A with
    | zero =>
      have eq := eq_of_subset_of_card_le ac (by omega)
      subst A; omega
    | succ n ih =>
      by_cases eq : A = C
      · subst A; omega
      obtain ⟨p,hp,⟨i,hi⟩,miss⟩ := c.cut A ac pos eq
      obtain ⟨j,jp,nj⟩ := not_subset.mp miss
      obtain ⟨ip,ia⟩ := mem_inter.mp hi
      obtain ⟨pm,pc⟩ := mem_restrict.mp hp
      have diff : j ≠ i := fun e => nj (e.symm ▸ ia)
      have two : ({j,i} : Points) = p := eq_of_subset_of_card_le
        (insert_subset jp (singleton_subset_iff.mpr ip))
        (by rw [pairs p pm,card_eq_two.mpr ⟨_,_,diff,rfl⟩])
      have inc : insert p (restrict E A) ⊆ restrict E (insert j A) := by
        refine insert_subset (mem_restrict.mpr ⟨pm,?_⟩) (restrict_mono _ (subset_insert _ _))
        rw [← two]
        exact insert_subset_insert _ (singleton_subset_iff.mpr ia)
      have le := card_le_card inc
      rw [card_insert_of_notMem (fun h => miss (mem_restrict.mp h).2)] at le
      have next := ih (insert j A) (insert_subset (pc jp) ac) (insert_nonempty _ _)
        (by rw [card_insert_of_notMem nj]; omega)
      rw [card_insert_of_notMem nj] at next
      omega
  obtain ⟨x,hx⟩ := c.nonempty
  have le := grow C.card {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _) (by omega)
  rw [card_singleton] at le
  omega

end LinkComponents

end A401266Lean
