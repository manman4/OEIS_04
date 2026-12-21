import A401266Lean.Representative

/-! The three remaining blocks after deleting a point of degree three. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def touches (K : Family) (p : Points) : Family :=
  K.filter fun t => (p ∩ t).Nonempty

def reached (K R : Family) : Family := R.biUnion (touches K)

theorem mem_reached {K R : Family} :
    T ∈ reached K R ↔ T ∈ K ∧ ∃ p ∈ R, (p ∩ T).Nonempty := by
  simp only [reached,touches,mem_biUnion,mem_filter]
  grind

theorem System.disjoint_at_cover_bound (h : System V H)
    (ha : alpha V H + H.card ≤ V.card) : (H : Set Points).PairwiseDisjoint id := by
  intro A hA B hB hab
  apply disjoint_left.mpr
  intro z za zb
  have := h.cap_if_small (h.inside A hA za)
  exact hab (card_le_one.mp (show (H.filter fun t => z ∈ t).card ≤ 1 from
    show degree H z ≤ 1 by omega) _ (mem_filter.mpr ⟨hA,za⟩) _ (mem_filter.mpr ⟨hB,zb⟩))

theorem System.block_or_pair (h : System V H) (x : ℕ) (ht : T ∈ H) :
    T ∈ restrict H (V.erase x) ∨ ∃ p ∈ row H (V.erase x) x, T = insert x p := by
  by_cases hx : x ∈ T
  · right
    refine ⟨T.erase x,mem_row.mpr ⟨?_,?_,by rwa [insert_erase hx]⟩,(insert_erase hx).symm⟩
    · exact fun _ hy => mem_erase.mpr ⟨(mem_erase.mp hy).1,h.inside _ ht (mem_erase.mp hy).2⟩
    · rw [card_erase_of_mem hx,h.triple _ ht]
  · exact Or.inl (mem_restrict.mpr ⟨ht,fun _ hy => mem_erase.mpr ⟨by
      rintro rfl
      exact hx hy,h.inside _ ht hy⟩⟩)

theorem System.cover_rows (h : System V H) {C : Points}
    (hk : Covers (restrict H (V.erase x)) C) (hr : Covers (row H (V.erase x) x) C) :
    Covers H C := by
  intro t ht
  rcases h.block_or_pair x ht with he|⟨p,hp,rfl⟩
  · exact hk _ he
  obtain ⟨a,ha,hh⟩ := hr _ hp
  exact ⟨a,mem_insert_of_mem ha,hh⟩

structure ThreeGroups (S : Points) (K R : Family) : Prop where
  sys : System S K
  size : K.card = 3
  sep : (K : Set Points).PairwiseDisjoint id
  pairs : R.card = 3
  matching : (R : Set Points).PairwiseDisjoint id
  sub : ∀ p ∈ R, p ⊆ S ∧ p.card = 2
  cross : ∀ p ∈ R, ∀ t ∈ K, ¬ p ⊆ t
  small : S.card ≤ 10

theorem System.three_groups (h : System V H) (hv : V.card ≤ 11)
    (ha : alpha V H + 4 ≤ V.card) (hc : H.card = 6) (hx : x ∈ V) (hd : degree H x = 3) :
    ThreeGroups (V.erase x) (restrict H (V.erase x)) (row H (V.erase x) x) := by
  have := h.erase_count x
  refine ⟨h.restrictTo _,by omega,(h.restrictTo _).disjoint_at_cover_bound ?_,
    (h.row_degree x).trans hd,h.row_matching (notMem_erase _ _),
    fun _ hp => ⟨(mem_row.mp hp).1,(mem_row.mp hp).2.1⟩,
    fun _ hp => (h.row_unused (notMem_erase _ _) hp).2,by rw [card_erase_of_mem hx]; omega⟩
  have := alpha_restrict_le (H:=H) (erase_subset x V)
  rw [card_erase_of_mem hx]
  omega

end A401266Lean
