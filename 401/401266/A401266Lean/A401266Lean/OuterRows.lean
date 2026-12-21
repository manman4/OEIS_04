import A401266Lean.MatchingReplay

/-! Any two outside points with no common triple labelled in the core give compatible rows. This applies in particular to any two points in a common outside triple. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}

def CompatibleRows (H : Family) (T : Points) (x y : ℕ) : Prop :=
  Disjoint (row H T x) (row H T y) ∧
  RowSearch.Hits (targets T (restrict H T) 7) (row H T x ∪ row H T y)

namespace System
variable (h : System V H)
include h

theorem outer_pair (ha : alpha V H ≤ 8) (hs : T ⊆ V) (hx : x ∈ V \ T)
    (hy : y ∈ V \ T) (ne : x ≠ y) (miss : ∀ z ∈ T, ¬ tag H x y z) :
    CompatibleRows H T x y := by
  refine ⟨h.rows_disjoint (mem_sdiff.mp hx).2 ne,?_⟩
  intro I hi
  by_contra! bad
  have fx : Free (row H T x) I := fun p hp => bad p (mem_union_left _ hp)
  have fy : Free (row H T y) I := fun p hp => bad p (mem_union_right _ hp)
  obtain ⟨z,hz,e⟩ := h.two_test ha hs hx hy ne hi fx fy
  exact miss z ((mem_targets.mp hi).1 hz) e

theorem outer_block (ha : alpha V H ≤ 8) (hs : T ⊆ V) (hd : D ∈ H)
    (out : D ⊆ V \ T) (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y) :
    CompatibleRows H T x y := by
  apply h.outer_pair ha hs (out hx) (out hy) ne
  intro z hz lab
  have eq := linear_iff_unique_pair.mp h.linear {x,y} (card_eq_two.mpr ⟨_,_,ne,rfl⟩)
    _ lab _ hd (subset_insert _ _) (insert_subset hx (singleton_subset_iff.mpr hy))
  exact (mem_sdiff.mp (out (eq ▸ mem_insert_self z ({x,y} : Points)))).2 hz

theorem outer_row (ha : alpha V H ≤ 8) (hs : T ⊆ V) (hx : x ∈ V \ T)
    {pick : Points → ℕ} (choice : ∀ W : Points, W.Nonempty → pick W ∈ W) :
    let M := row H T x
    let E := unused (restrict H T) T
    RowSearch.Feasible E (targets T (restrict H T) 8) M ∧
    SideLayers.Trace pick true E (T \ omitted H T x) M.card M := by
  have m := h.row_pairs (mem_sdiff.mp hx).2
  have fe := h.link_feasible ha hs hx
  have eq : T \ omitted H T x = (row H T x).biUnion id := by
    have := m.union_sub
    ext; simp [omitted]; grind
  have g : PairsOn (T \ omitted H T x) (row H T x) := by
    rw [eq]
    exact ⟨fun p hp _ hz => mem_biUnion.mpr ⟨p,hp,hz⟩,m.size,m.sep⟩
  exact ⟨fe,SideLayers.reconstruct choice g fe.1 le_rfl (fun _ => eq.symm)⟩

end System

end A401266Lean
