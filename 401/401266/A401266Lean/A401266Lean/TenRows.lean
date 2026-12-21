import A401266Lean.SideMatching

/-! The fifteen-point core for the (10,8) split and the exact label demands. Deleting any core point gives the degree cap from the fourteen-point bound. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace Sides
variable (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include s
include h hv hc

theorem fifteen_stats (hd : D ∈ restrict H X) (sum : ∑ i ∈ D, degree (restrict H X) i = 5)
    (cy : (restrict H Y).card = 8) (floor14 : Min14 V H) :
    let T := coreSet a b Y D
    T.card = 15 ∧ (restrict H T).card = 17 ∧
      ∀ y ∈ Y, 3 ≤ degree (restrict H T) y ∧ degree (restrict H T) y ≤ 6 ∧
        (row H (X \ D) y).card = degree (restrict H T) y - 3 := by
  have o : Oriented V H a b c d X Y := Or.inl s
  obtain ⟨sz,ct⟩ := (o.core_table h hv hc hd).2.1 s.cx cy sum
  refine ⟨sz,ct,?_⟩
  intro y hy
  have yt : y ∈ coreSet a b Y D := Oriented.core_mem hy
  have sub := o.core_sub (mem_restrict.mp hd).2
  have er := (h.restrictTo (coreSet a b Y D)).erase_count y
  rw [restrict_again H (erase_subset _ _)] at er
  have lower := floor14 _ ((erase_subset y _).trans sub) (by rw [card_erase_of_mem yt,sz])
  obtain ⟨lo,e,_⟩ := o.core_degree h hv hc hd hy
  have eq := (e sz).2
  omega

omit hv hc in
theorem fifteen_support (hx : x ∈ X \ D) :
    let T := coreSet a b Y D
    T.filter (fun z => z ∈ neighbors H V x ∧ ¬ ∃ p ∈ row H (X \ D) z, x ∈ p) =
      (row H T x).biUnion id := by
  have o : Oriented V H a b c d X Y := Or.inl s
  let T := coreSet a b Y D
  have out : x ∈ V \ T := by unfold T; rw [o.outside]; exact hx
  have m := h.row_pairs (mem_sdiff.mp out).2
  ext z
  rw [mem_filter,← o.outside (D := D)]
  exact ⟨fun zt => (h.remaining_iff out zt.1).mpr zt.2,fun e =>
    ⟨m.union_sub e,(h.remaining_iff out (m.union_sub e)).mp e⟩⟩

omit hv hc in
theorem fifteen_matching (ha : alpha V H ≤ 8) (hd : D ∈ restrict H X) (hx : x ∈ X \ D)
    {pick : Points → ℕ} (choice : ∀ W : Points, W.Nonempty → pick W ∈ W) :
    let T := coreSet a b Y D
    let E := (unused (restrict H T) T).filter (fun p => (p ∩ Y).Nonempty)
    let M := row H T x
    let S := T.filter (fun z => z ∈ neighbors H V x ∧ ¬ ∃ p ∈ row H (X \ D) z, x ∈ p)
    RowSearch.Feasible E (targets T (restrict H T) 8) M ∧
      SideLayers.Trace pick true E S M.card M := by
  have o : Oriented V H a b c d X Y := Or.inl s
  let T := coreSet a b Y D
  have out : x ∈ V \ T := by unfold T; rw [o.outside]; exact hx
  have m := h.row_pairs (mem_sdiff.mp out).2
  have fe := h.link_feasible ha (o.core_sub (mem_restrict.mp hd).2) out
  have sub : row H T x ⊆ (unused (restrict H T) T).filter (fun p => (p ∩ Y).Nonempty) :=
    fun _ hp => mem_filter.mpr ⟨fe.1 hp,s.meets_right h hd hx hp⟩
  have eq := s.fifteen_support (D := D) h hx
  dsimp only
  rw [eq]
  have cover : PairsOn ((row H T x).biUnion id) (row H T x) :=
    ⟨fun p hp _ hz => mem_biUnion.mpr ⟨p,hp,hz⟩,m.size,m.sep⟩
  exact ⟨⟨sub,fe.2⟩,SideLayers.reconstruct choice cover sub le_rfl (fun _ => rfl)⟩

end Sides

end A401266Lean
