import A404254Lean.NoFourCommon
import A404254Lean.Matching

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

variable {V C R T : Vertices}

namespace FarPair
noncomputable def singles (G : Graph) (R : Vertices) (u v : ℕ) :=
  R.filter fun x => ¬(G.adj x u ∧ G.adj x v)
noncomputable def both (G : Graph) (u v x : ℕ) : ℕ :=
  if G.adj x u ∧ G.adj x v then 1 else 0
variable (h : G.FarPair V C R u v) (n : C.card = 3)
include h n

theorem restSixteen : R.card = 16 := by
  have := h.farRestSize
  omega

theorem missFloor (m : x ∈ R) :
    5 + (G.nbr C x).card + both G u v x ≤ (G.miss R x).card := by
  have s' := h.restSixteen n
  unfold both
  split
  · rename_i e
    have sub : insert u (insert v (G.nbr R x ∪ G.nbr C x)) ⊆ G.nbr V x := by
      apply insert_subset (mem_filter.mpr ⟨h.left,e.1⟩)
      apply insert_subset (mem_filter.mpr ⟨h.right,e.2⟩)
      exact union_subset (fun _ t' => mem_filter.mpr
        ⟨h.restSubset (mem_filter.mp t').1,(mem_filter.mp t').2⟩)
        (fun _ t' => mem_filter.mpr ⟨(h.cmem (mem_filter.mp t').1).1,(mem_filter.mp t').2⟩)
    have dis : Disjoint (G.nbr R x) (G.nbr C x) :=
      disjoint_left.mpr fun _ r c => (h.rmem (mem_filter.mp r).1).2.2.2 (mem_filter.mp c).1
    have a' : u ∉ G.nbr R x ∪ G.nbr C x := fun r => (mem_union.mp r).elim
      (fun l => (h.rmem (mem_filter.mp l).1).2.1 rfl)
      (fun l => (h.cmem (mem_filter.mp l).1).2.1.1 rfl)
    have b' : v ∉ G.nbr R x ∪ G.nbr C x := fun r => (mem_union.mp r).elim
      (fun l => (h.rmem (mem_filter.mp l).1).2.2.1 rfl)
      (fun l => (h.cmem (mem_filter.mp l).1).2.2.1 rfl)
    have d := (card_le_card sub).trans (degreeEleven h.size h.free h.hit x (h.restSubset m))
    rw [card_insert_of_notMem (by simp [h.off.1,a']),card_insert_of_notMem b',
      card_union_of_disjoint dis] at d
    have := G.card_nbr_add_miss m
    omega
  · have := h.restBound m
    omega

omit n in
theorem singleSideBound (mi : i ∈ C) :
    (G.miss R u ∩ G.miss R i).card ≤ 2 := by
  obtain ⟨si,ui,vi⟩ := h.cmem mi
  have d := atMostThreeCommon h.size h.free h.hit _ h.left _ si ui.1 ui.2
  have sub : insert v (G.miss R u ∩ G.miss R i) ⊆ G.miss V u ∩ G.miss V i := by
    apply insert_subset (mem_inter.mpr
      ⟨mem_filter.mpr ⟨h.right,h.off.1.symm,h.off.2⟩,
       mem_filter.mpr ⟨h.right,vi.1,fun a' => vi.2 (G.symm a')⟩⟩)
    intro l ml
    obtain ⟨r,s'⟩ := mem_inter.mp ml
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨h.restSubset (mem_filter.mp r).1,(mem_filter.mp r).2⟩,
      mem_filter.mpr ⟨h.restSubset (mem_filter.mp s').1,(mem_filter.mp s').2⟩⟩
  have k' := (card_le_card sub).trans d
  rw [card_insert_of_notMem (fun (e : v ∈ G.miss R u ∩ G.miss R i) =>
    (h.rmem (mem_filter.mp (mem_inter.mp e).1).1).2.2.1 rfl)] at k'
  omega

omit n in
theorem farSwap : G.FarPair V C R v u :=
  ⟨h.size,h.free,h.hit,h.right,h.left,G.compl.symm h.off,
   h.common.trans (inter_comm ..),by rw [h.rest,insert_comm]⟩

omit n in
theorem bothSides (mi : i ∈ C) :
    (G.compl.nbr (singles G R u v) i).card ≤ 4 := by
  have sub : G.compl.nbr (singles G R u v) i ⊆
      (G.miss R u ∩ G.miss R i) ∪ (G.miss R v ∩ G.miss R i) := by
    intro l ml
    obtain ⟨p',q'⟩ := mem_filter.mp ml
    obtain ⟨r,s'⟩ := mem_filter.mp p'
    have a' : l ∈ G.miss R i := mem_filter.mpr ⟨r,q'.1.symm,q'.2⟩
    by_cases e : G.adj l u
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr
        ⟨r,(h.rmem r).2.2.1,fun b' => s' ⟨e,G.symm b'⟩⟩,a'⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr
        ⟨r,(h.rmem r).2.1,fun b' => e (G.symm b')⟩,a'⟩)
  exact ((card_le_card sub).trans (card_union_le ..)).trans
    (Nat.add_le_add (h.singleSideBound mi) (h.farSwap.singleSideBound mi))

theorem singleCost :
    (∑ x ∈ singles G R u v, (3 - (G.nbr C x).card)) ≤ 12 := by
  have eq : (∑ x ∈ singles G R u v, (3 - (G.nbr C x).card)) =
      ∑ x ∈ singles G R u v, (G.compl.nbr C x).card := by
    apply sum_congr rfl
    intro l ml
    have r := (h.rmem (mem_filter.mp ml).1).2.2.2
    rw [comp_nbr_eq r,card_sdiff_of_subset (nbr_subset ..),n]
  rw [eq,cross_sum]
  have d := sum_bound _ 4 (fun i mi => h.bothSides (i := i) mi)
  rw [n] at d
  exact d

end FarPair

end A404254Lean.Graph
