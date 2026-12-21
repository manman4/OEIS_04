import A401266Lean.PairOrder

/-! Once a pair is taken, its two endpoints leave the pool. The unpaired seventh row is still needed at the final step. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace SevenOutside
variable {W p q : Points} {D F : Family} (g : SevenOutside V T H D W)
include g

theorem remaining (sub : F ⊆ D) :
    (W \ F.biUnion id).card = 7 - 2 * F.card := by
  have m : PairsOn W F := ⟨fun _ hp => g.pairs.sub _ (sub hp),
    fun _ hp => g.pairs.size _ (sub hp),fun _ hp _ hq => g.pairs.sep (sub hp) (sub hq)⟩
  rw [card_sdiff_of_subset m.union_sub,g.seven,m.union_card,Nat.mul_comm]

theorem pool_bound (sub : F ⊆ D) {pool : Points} {f : ℕ → ℕ} {n : ℕ}
    (inj : Set.InjOn f W) (step : F.card + n = 4)
    (retain : (W \ F.biUnion id).image f ⊆ pool) : 2*n - 1 ≤ pool.card := by
  have he := card_le_card retain
  rw [card_image_of_injOn (inj.mono (show ↑(W \ F.biUnion id) ⊆ (W : Set ℕ) from
    fun _ hz => sdiff_subset hz)),g.remaining sub] at he
  omega

theorem no_cross (hp : p ∈ D) (hx : x ∈ p) (hy : y ∉ p) :
    ({x,y} : Points) ∉ D := by
  intro hq
  have ne : p ≠ ({x,y} : Points) := fun e => hy (by rw [e]; simp)
  exact disjoint_left.mp (g.pairs.sep hp hq ne) hx (mem_insert_self _ _)

theorem pair_and_point (hp : p ∈ D) (hq : q ∈ D) (sub : q ⊆ insert x p) : q = p := by
  by_contra ne
  have le : q ⊆ ({x} : Points) := by
    intro a ha
    exact mem_singleton.mpr ((mem_insert.mp (sub ha)).resolve_right
      (disjoint_left.mp (g.pairs.sep hq hp ne) ha))
  have := card_le_card le
  rw [g.pairs.size q hq,card_singleton] at this
  omega

theorem two_pairs {u : Points} (hp : p ∈ D) (hq : q ∈ D)
    (hu : u ∈ D) (sub : u ⊆ p ∪ q) : u = p ∨ u = q := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < u.card by rw [g.pairs.size _ hu]; decide)
  rcases mem_union.mp (sub ha) with hpa|hqa
  · exact Or.inl (by by_contra ne; exact disjoint_left.mp (g.pairs.sep hu hp ne) ha hpa)
  · exact Or.inr (by by_contra ne; exact disjoint_left.mp (g.pairs.sep hu hq ne) ha hqa)

end SevenOutside

end A401266Lean
