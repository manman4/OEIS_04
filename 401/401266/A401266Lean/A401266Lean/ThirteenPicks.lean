import A401266Lean.ThroughTwentyTwo
import A401266Lean.Bounds

/-! At order twenty-six the lower bound for a thirteen-point selection saturates the average. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {W S : Points} {M : Family}

theorem restrict_again (H : Family) (hs : S ⊆ W) :
    restrict (restrict H W) S = restrict H S := by
  ext t
  simp only [mem_restrict]
  exact ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,m.2.trans hs⟩,m.2⟩⟩

theorem degree_mono {K : Family} (sub : K ⊆ H) (x : ℕ) : degree K x ≤ degree H x :=
  card_le_card (filter_subset_filter _ sub)

namespace System
variable (h : System V H)
include h

theorem regular_when_full {d : ℕ} (cap : ∀ z ∈ V, degree H z ≤ d)
    (eq : H.card * 3 = V.card * d) : ∀ z ∈ V, degree H z = d := by
  intro z hz
  by_contra ne
  have lt := sum_lt_sum cap ⟨z,hz,lt_of_le_of_ne (cap _ hz) ne⟩
  rw [sum_const_nat (m:=d) (fun _ _ => rfl),h.degree_sum,eq] at lt
  exact (lt_irrefl _) lt

theorem twenty_six_bound (hv : V.card = 26) :
    H.card ≤ 104 ∧ ∀ z ∈ V, degree H z ≤ 12 := by
  have cap (z : ℕ) (hz : z ∈ V) : degree H z ≤ 12 := by
    have := h.degree_bound hz
    omega
  have le := sum_le_sum cap
  rw [sum_const_nat (m:=12) (fun _ _ => rfl),h.degree_sum,hv] at le
  exact ⟨by omega,cap⟩

theorem pick_thirteen (hv : V.card = 26) (ha : alpha V H ≤ 8) (hx : x ∈ V)
    (g : Layout (V.erase x) {y} M) (hr : row H (V.erase x) x ⊆ M)
    (s : Picks (V.erase x) {y} M S) :
    S.card = 13 ∧ alpha S (restrict H S) ≤ 7 ∧ 13 ≤ (restrict H S).card := by
  have e := g.pair_count
  rw [card_erase_of_mem hx,hv,card_singleton] at e
  have sc := s.size g
  rw [card_singleton] at sc
  have le := h.pick_alpha hx g hr s
  have c : S.card = 13 := by omega
  exact ⟨c,by omega,(h.restrictTo S).thirteen_lower c (by omega)⟩

theorem full_twenty_six (hv : V.card = 26) (ha : alpha V H ≤ 8)
    (hx : x ∈ V) (hmax : ∀ z ∈ V, degree H z ≤ degree H x)
    (hy : y ∈ V.erase x \ neighbors H V x)
    (g : Layout (V.erase x) {y} M) (hr : row H (V.erase x) x ⊆ M) :
    H.card = 104 ∧ (∀ z ∈ V, degree H z = 12) ∧ M = row H (V.erase x) x ∧
    ∀ S, Picks (V.erase x) {y} M S → (restrict H S).card = 13 := by
  let K := restrict H (V.erase x)
  have sys : System (V.erase x) K := h.restrictTo _
  obtain ⟨low,eq⟩ := g.average sys (k:=13) (fun S s => by
    rw [restrict_again _ s.sub]
    exact (h.pick_thirteen hv ha hx g hr s).2.2)
  have bound := sys.weight_identity {y}
  have none : restrict K {y} = ∅ := eq_empty_of_forall_notMem (fun t ht =>
    sys.small_free (s:={y}) (by simp) _ (mem_restrict.mp ht).1 (mem_restrict.mp ht).2)
  rw [none,card_empty,sum_singleton,card_singleton,show Nat.choose 1 2 = 0 by decide] at bound
  have dy := (degree_mono (show K ⊆ H from filter_subset _ _) y).trans
    (hmax y (mem_erase.mp (mem_sdiff.mp hy).1).2)
  have count : K.card + degree H x = H.card := h.erase_count x
  obtain ⟨le,cap⟩ := h.twenty_six_bound hv
  have m : H.card = 104 := by omega
  have reg := h.regular_when_full cap (by rw [hv,m])
  refine ⟨m,reg,(eq_of_subset_of_card_le hr ?_).symm,?_⟩
  · have := g.pair_count
    rw [card_erase_of_mem hx,hv,card_singleton] at this
    rw [h.row_degree,reg x hx]
    omega
  · intro S s
    have exactCount := eq (by omega) S s
    rwa [restrict_again _ s.sub] at exactCount

end System

end A401266Lean
