import A401266Lean.TwentyCap

/-! A transversal contains the fixed points and exactly one endpoint of each matched pair. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

structure Layout (W U : Points) (M : Family) : Prop where
  fixed : U ⊆ W
  pairs : PairsOn (W \ U) M
  full : M.biUnion id = W \ U

structure Picks (W U : Points) (M : Family) (S : Points) : Prop where
  sub : S ⊆ W
  fixed : U ⊆ S
  one : ∀ p ∈ M, (p ∩ S).card = 1

variable {W S : Points} {M : Family}

theorem System.layout (h : System V H) (hu : U ⊆ V.erase x \ neighbors H V x)
    (he : (V.erase x \ U).card % 2 = 0) :
    ∃ M, row H (V.erase x) x ⊆ M ∧ Layout (V.erase x) U M := by
  have g : PairsOn (V.erase x \ U) (row H (V.erase x) x) := by
    refine ⟨?_,fun _ hp => (mem_row.mp hp).2.1,h.row_matching (notMem_erase _ _)⟩
    intro p hp z hz
    exact mem_sdiff.mpr ⟨(mem_row.mp hp).1 hz,fun hm =>
      (mem_sdiff.mp (hu hm)).2 (mem_biUnion.mpr ⟨p,hp,hz⟩)⟩
  obtain ⟨M,sub,j,eq⟩ := g.complete he
  exact ⟨M,sub,hu.trans sdiff_subset,j,eq⟩

theorem Layout.pair_count (g : Layout W U M) : M.card * 2 = W.card - U.card := by
  rw [← g.pairs.union_card,g.full,card_sdiff_of_subset g.fixed]

theorem Picks.size (s : Picks W U M S) (g : Layout W U M) :
    S.card = U.card + M.card := by
  let F := fun p : Points => p ∩ S
  have d : (M : Set Points).PairwiseDisjoint F := by
    intro p hp q hq ne
    exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp (g.pairs.sep hp hq ne)
      (mem_inter.mp ha).1 (mem_inter.mp hb).1
  have eq : M.biUnion F = S \ U := by
    ext z
    constructor
    · intro hm
      obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hm
      obtain ⟨zp,zs⟩ := mem_inter.mp hz
      exact mem_sdiff.mpr ⟨zs,(mem_sdiff.mp (g.pairs.sub _ hp zp)).2⟩
    intro hz
    obtain ⟨zs,nu⟩ := mem_sdiff.mp hz
    have hw := mem_sdiff.mpr ⟨s.sub zs,nu⟩
    rw [← g.full] at hw
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hw
    exact mem_biUnion.mpr ⟨p,hp,mem_inter.mpr ⟨hz,zs⟩⟩
  have e := card_sdiff_add_card_eq_card s.fixed
  rw [← eq,card_biUnion d,sum_const_nat (m:=1) (f:=fun p => (F p).card) s.one] at e
  omega

theorem Picks.free (s : Picks W U M S) (g : Layout W U M) : Free M S := by
  intro p hp hs
  have := s.one _ hp
  rw [inter_eq_left.mpr hs,g.pairs.size _ hp] at this
  omega

theorem System.pick_alpha (h : System V H) (hx : x ∈ V)
    (g : Layout (V.erase x) U M) (hr : row H (V.erase x) x ⊆ M)
    (s : Picks (V.erase x) U M S) : alpha S (restrict H S) + 1 ≤ alpha V H := by
  obtain ⟨t,ht,hf,hc⟩ := alpha_attained (h.restrictTo S)
  have sub := ht.trans s.sub
  have fr := (h.free_insert sub (x:=x)).mpr ⟨(free_restrict ht).mp hf,
    fun _ hp => (s.free g).subset ht _ (hr hp)⟩
  have le := le_alpha (insert_subset hx (sub.trans (erase_subset _ _))) fr
  rw [card_insert_of_notMem (fun hm => notMem_erase _ _ (sub hm)),hc] at le
  exact le

theorem System.pick_eleven (h : System V H) (hv : V.card = 20) (ha : alpha V H ≤ 7)
    (hx : x ∈ V) (hu : U.card = 3) (g : Layout (V.erase x) U M)
    (hr : row H (V.erase x) x ⊆ M) (s : Picks (V.erase x) U M S) :
    S.card = 11 ∧ alpha S (restrict H S) ≤ 6 ∧ 9 ≤ (restrict H S).card := by
  have e := g.pair_count
  rw [card_erase_of_mem hx,hv,hu] at e
  have le := h.pick_alpha hx g hr s
  have sc := s.size g
  have c : S.card = 11 := by omega
  exact ⟨c,by omega,(h.restrictTo S).eleven_count_six c (by omega)⟩

end A401266Lean
