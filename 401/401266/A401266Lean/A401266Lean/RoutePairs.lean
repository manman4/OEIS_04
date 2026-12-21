import A401266Lean.RouteRows

/-! Every row edge meets the eleven-point side. Counting incidences at the five other core points separates the five crossing edges from the two internal edges. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace SevenRoutes
variable {R : Points} {E : Family} {k : ℕ}

theorem split_matching {M : Family} (m : PairsOn T M)
    (meet : ∀ p ∈ M, (p ∩ X).Nonempty) (cover : T \ X ⊆ M.biUnion id) :
    (M.filter fun p => ¬ p ⊆ X).card = (T \ X).card := by
  have val (p : Points) (hp : p ∈ M) :
      (p ∩ (T \ X)).card = if ¬ p ⊆ X then 1 else 0 := by
    have sub := m.sub p hp
    have eq : p ∩ (T \ X) = p \ X := by ext; simp; grind
    rw [eq]
    split
    · next miss =>
      have lo := card_pos.mpr (sdiff_nonempty.mpr miss)
      have pos := card_pos.mpr (meet _ hp)
      have sz := m.size p hp
      have := card_sdiff_add_card_inter p X
      omega
    · next inside =>
      rw [sdiff_eq_empty_iff_subset.mpr (not_not.mp inside),card_empty]
  have sum := degree_sum_on M (T \ X)
  have one (x : ℕ) (hx : x ∈ T \ X) : degree M x = 1 := by
    rw [m.degree_at,if_pos (cover hx)]
  rw [sum_const_nat one,Nat.mul_one,sum_congr rfl val,← sum_filter,← card_eq_sum_ones] at sum
  exact sum.symm

namespace Route
variable (g : Route Y (restrict H Y) D R E k)
    (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23)
include g s h

theorem meet (hx : x ∈ R) (hp : U ∈ row H (coreSet a b X D) x) : (U ∩ X).Nonempty := by
  by_contra empty
  obtain ⟨sub,sz,ht⟩ := mem_row.mp hp
  have o : Oriented V H a b c d Y X := Or.inr s
  have out : x ∈ V \ coreSet a b X D := by rw [o.outside]; exact (g.2.2.1 x hx).1
  have st : insert x U ⊆ V \ X := by
    have av := h.inside _ ht
    intro y hy
    refine mem_sdiff.mpr ⟨av hy,?_⟩
    intro m
    rcases mem_insert.mp hy with rfl|e
    · exact (mem_sdiff.mp out).2 (Oriented.core_mem m)
    · exact empty ⟨y,mem_inter.mpr ⟨e,m⟩⟩
  have mem := mem_restrict.mpr ⟨ht,st⟩
  rw [(s.complements h).1] at mem
  have inside := g.through hx _ mem (mem_insert_self _ _)
  rw [← o.outside] at inside
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < U.card)
  exact (mem_sdiff.mp (inside (mem_insert_of_mem hy))).2 (sub hy)

include hv
theorem split (hx : x ∈ R) (ha : alpha V H ≤ 8) :
    let T := coreSet a b X D
    let M := row H T x
    (M.filter fun p => ¬ p ⊆ X).card = 5 ∧ (M.filter fun p => p ⊆ X).card = 2 ∧
      RowSearch.Feasible (unused (restrict H T) T) (targets T (restrict H T) 8) M := by
  have o : Oriented V H a b c d Y X := Or.inr s
  let T := coreSet a b X D
  have out : x ∈ V \ T := by unfold T; rw [o.outside]; exact (g.2.2.1 x hx).1
  have m := h.row_pairs (mem_sdiff.mp out).2
  have cover : T \ X ⊆ (row H T x).biUnion id := by
    intro y hy
    by_contra miss
    exact (mem_sdiff.mp hy).2 (g.omitted_sub s h hv hx (mem_sdiff.mpr ⟨sdiff_subset hy,miss⟩))
  have num := (g.sizes s h hv hx).1
  have cnt := split_matching m (fun _ hp => g.meet s h hx hp) cover
  have sz : T.card = 16 := by
    unfold T coreSet
    rw [card_union_of_disjoint (o.separate g.sub),o.base_size,s.cx,
      h.triple _ (mem_restrict.mp g.1).1]
  rw [card_sdiff_of_subset (show X ⊆ T from fun _ e => Oriented.core_mem e),sz,s.cx] at cnt
  have eq := card_filter_add_card_filter_not (s := row H T x) (fun p => p ⊆ X)
  unfold T at eq cnt
  exact ⟨cnt,by omega,h.link_feasible ha (o.core_sub g.sub) out⟩

end Route
end SevenRoutes

end A401266Lean
