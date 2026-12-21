import A401266Lean.PairVisits
import A401266Lean.RoutePresentation
import A401266Lean.RouteFilters

/-! The primary and alternate generators have the same preimages of each
restriction, including multiplicity. The list order of unused pairs may differ.
The common degree filter is applied to the unordered multiset of blocks. -/

namespace A401266Lean.RouteSelections
open Finset SevenRoutes CheckOrders

variable {X : Points} {H : Family} {L R : List Points}
  {a b w : ℕ}

noncomputable section
open scoped Classical

def primary (H : Family) (X : Points) (a b k w : ℕ) (L : List Points) :=
  (grids X L k w).filter fun t =>
    tests (whole H X a b) a b t ∧ Ordered k (table L t)

def alternate (H : Family) (X : Points) (a b k w : ℕ) (R : List Points) :=
  (grids X R k w).filter fun t =>
    tests (grouped H X a b) a b t ∧ least k (table R t)

/-- Either visit order for unused pairs gives the same indexed triples of
choices. The equality is before projection, so no duplicate is discarded. -/
theorem same_grids (ne : a ≠ b) (away : Disjoint X ({a,b} : Points))
    (inside : ∀ t ∈ H, t ⊆ X)
    (hx : alpha X H ≤ 6) (bound : X ⊆ range w)
    (el : L.toFinset = unused H X) (nd : L.Nodup)
    (perm : L.Perm R) (k : ℕ) :
    primary H X a b k w L = alternate H X a b k w R := by
  have eq : R.toFinset = L.toFinset := by
    ext p
    simpa only [List.mem_toFinset] using (perm.mem_iff (a := p)).symm
  have eg : grids X R k w = grids X L k w := by simp only [grids,eq]
  unfold primary alternate
  rw [eg]
  apply filter_congr
  intro t ht
  rw [tests_iff ne away inside hx bound el ht,order_perm perm nd ht]
  refine and_congr_right fun good => equivalent k ?_
  exact distinct (eg.symm ▸ ht) good.1 good.2.1

/-- Row tags represent the three new vertices, distinct from all row bits. -/
def blocks (baseBlocks : Multiset ℕ) (t : Table) : Multiset ℕ :=
  baseBlocks + ↑((t.u.key.map fun e => 8192 ||| e) ++
    (t.v.key.map fun e => 16384 ||| e) ++ (t.w.key.map fun e => 32768 ||| e) : List ℕ)

theorem blocks_perm (perm : L.Perm R) (B : Multiset ℕ) (t : Grid) :
    blocks B (table L t) = blocks B (table R t) := by
  have row (p : Pick) (tag : ℕ) :
      (((encodeRow L p).key).map fun e => tag ||| e).Perm
        (((encodeRow R p).key).map fun e => tag ||| e) :=
    ((tail_perm perm p.1).cons _ |>.cons _).map _
  unfold blocks
  exact congrArg (B + ·) (Multiset.coe_eq_coe.mpr
    (((row t.1 8192).append (row t.2.1 16384)).append (row t.2.2 32768)))

/-- Count preimages, not distinct images. B includes the common internal
blocks and the inserted triple. The predicate may impose all degree tests. -/
def multiplicity (S : Finset Grid) (L : List Points) (B : Multiset ℕ)
    (keep : Multiset ℕ → Prop) (out : Multiset ℕ) :=
  (S.filter fun t => keep (blocks B (table L t)) ∧ blocks B (table L t) = out).card

theorem same_multiplicity (ne : a ≠ b) (away : Disjoint X ({a,b} : Points))
    (inside : ∀ t ∈ H, t ⊆ X)
    (hx : alpha X H ≤ 6) (bound : X ⊆ range w)
    (el : L.toFinset = unused H X) (er : R.toFinset = unused H X)
    (nl : L.Nodup) (nr : R.Nodup) (k : ℕ) (B : Multiset ℕ)
    (keep : Multiset ℕ → Prop) (out : Multiset ℕ) :
    multiplicity (primary H X a b k w L) L B keep out =
      multiplicity (alternate H X a b k w R) R B keep out := by
  have perm : L.Perm R := by
    apply (List.perm_ext_iff_of_nodup nl nr).mpr
    intro p
    rw [← List.mem_toFinset,← List.mem_toFinset,el,er]
  rw [same_grids ne away inside hx bound el nl perm]
  simp only [multiplicity,blocks_perm perm]

/-- Check 7 on the numbered eleven-point side. The pair order can in
particular be the lexicographic order of two-element combinations. No
extension to a 23-point system is needed for this comparison. -/
theorem check_seven_counts (inside : ∀ t ∈ H, t ⊆ range 11)
    (hx : alpha (range 11) H ≤ 6) (nd : L.Nodup)
    (pairs : L.toFinset = (range 11).powersetCard 2) (k : ℕ)
    (B : Multiset ℕ) (keep : Multiset ℕ → Prop) (out : Multiset ℕ) :
    let P := byPairs H L
    let Q := byNumber H 11
    multiplicity (primary H (range 11) 11 12 k 11 P) P B keep out =
      multiplicity (alternate H (range 11) 11 12 k 11 Q) Q B keep out := by
  obtain ⟨nl,el⟩ := byPairs_spec H nd pairs
  obtain ⟨nr,er⟩ := byNumber_spec H 11
  have away : Disjoint (range 11) ({11,12} : Points) := by
    refine disjoint_left.mpr fun x hx h => ?_
    simp only [mem_insert,mem_singleton] at h
    have := mem_range.mp hx
    omega
  exact same_multiplicity (by decide : (11:ℕ) ≠ 12) away inside hx
    (Subset.refl _) el er nl nr k B keep out

end
end A401266Lean.RouteSelections
