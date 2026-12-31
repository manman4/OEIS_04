import A404254Lean.Term25.Patterns

namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

def record (seen : Finset Vertices) : List Vertices → Finset Vertices
  | [] => seen
  | b :: bs => record (if b ∈ seen then seen else insert b seen) bs

theorem record_spec (seen : Finset Vertices) (bs : List Vertices) (b : Vertices) :
    b ∈ record seen bs ↔ b ∈ seen ∨ b ∈ bs := by
  induction bs generalizing seen with
  | nil => simp [record]
  | cons a as ih =>
    rw [record,ih,List.mem_cons]
    split
    next h =>
      by_cases e : b = a
      · simp [e,h]
      simp [e]
    rw [mem_insert]
    tauto

noncomputable def slots (xs : List ℕ) (P : Vertices) : Vertices :=
  (range xs.length).filter fun i => ∃ h : i < xs.length, xs[i] ∈ P

theorem slot_mem {xs : List ℕ} {i : ℕ} (h : i < xs.length) (P : Vertices) :
    i ∈ slots xs P ↔ xs[i] ∈ P :=
  ⟨fun t => by obtain ⟨_,e⟩ := (mem_filter.mp t).2; exact e,
    fun e => mem_filter.mpr ⟨mem_range.mpr h,h,e⟩⟩

theorem slots_injective {xs : List ℕ} {C P Q : Vertices} (u : xs.toFinset = C)
    (p : P ⊆ C) (q : Q ⊆ C) (e : slots xs P = slots xs Q) : P = Q := by
  ext i
  by_cases j : i ∈ C
  · rw [← u,List.mem_toFinset] at j
    obtain ⟨y,h,rfl⟩ := List.mem_iff_getElem.mp j
    rw [← slot_mem h P,← slot_mem h Q,e]
  exact iff_of_false (fun t => j (p t)) (fun t => j (q t))

def Numbering (row : ℕ → ℕ) (C : Vertices) (xs : List ℕ) :=
  xs.Nodup ∧ xs.toFinset = C ∧ xs.length = C.card ∧ xs.Pairwise (fun i j => row i ≤ row j)

/-- Finite support of a projected row table. T is only observed on
H, C and the extra vertex. The induced graph on H and C stays fixed.
The fifth row U can vary with the pattern b. -/
noncomputable def trials (G : Graph) (H C : Vertices) :=
  (H.powerset ×ˢ C.powerset).filter fun p =>
    ∃ (T : Graph) (x : ℕ), x ∉ H ∪ C ∧
      (∀ i ∈ H ∪ C, ∀ j ∈ H ∪ C, T.adj i j ↔ G.adj i j) ∧
      T.nbr H x = p.1 ∧ T.nbr C x = p.2 ∧ Trial T H C x

noncomputable def replay (G : Graph) (H : Vertices) (order : Vertices → List ℕ)
    (C : Vertices) : Finset Vertices :=
  let raw := (trials G H C).toList.map fun p => slots (order C) p.2
  C.powerset.filter fun P => slots (order C) P ∈ record ∅ raw

theorem replay_iff {G : Graph} {C H P : Vertices} {order : Vertices → List ℕ}
    (num : (order C).toFinset = C) :
    P ∈ replay G H order C ↔ ∃ U, (U,P) ∈ trials G H C := by
  simp only [replay,mem_filter,record_spec,notMem_empty,false_or,List.mem_map,mem_toList]
  constructor
  · rintro ⟨p,⟨U,Q⟩,t,e⟩
    have sub := (mem_product.mp (mem_filter.mp t).1).2
    have eq : Q = P := slots_injective num (mem_powerset.mp sub) (mem_powerset.mp p) e
    exact ⟨U,eq ▸ t⟩
  rintro ⟨U,t⟩
  exact ⟨(mem_product.mp (mem_filter.mp t).1).2,(U,P),t,rfl⟩

/-- The external check supplies only bounds and a coloring on the
projected patterns. No assumption of coverage for actual fifth rows. -/
def PatternOutput := ∀ (G : Graph) (H M : Vertices), H.card = 14 → Inside G H →
  SeesTwo G H → M.card = 10 → Disjoint H M →
  ∃ code : Vertices → ℕ, Set.InjOn code ↑H.powerset ∧
    ∀ order, (∀ C, Numbering (code ∘ G.nbr H) C (order C)) →
      (∀ C, FourClique G M C → howMany (replay G H order C) 3 < 2 ∧
        howMany (replay G H order C) 2 < 6) ∧
      ∃ color, Coloring (Projected (TableEdge G M (replay G H order)) (code ∘ G.nbr H)) color

theorem table_of_output (out : PatternOutput) : InsideTable := by
  intro G H M k i a n d
  obtain ⟨code,_,bounds⟩ := out G H M k i a n d
  let row := code ∘ G.nbr H
  have picks (C : Vertices) : ∃ xs, Numbering row C xs := by
    obtain ⟨xs,t,u,l,q,_⟩ := permute_rows C row
    exact ⟨xs,t,u,l,q⟩
  let order := fun C => Classical.choose (picks C)
  have fixed : ∀ C, Numbering row C (order C) := fun C => Classical.choose_spec (picks C)
  refine ⟨replay G H order,row,?_,bounds order fixed⟩
  intro C _ x m t
  obtain ⟨j,o⟩ := mem_sdiff.mp m
  apply (replay_iff (order:=order) (fixed C).2.1).mpr
  exact ⟨G.nbr H x,mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_powerset.mpr (G.nbr_subset ..),mem_powerset.mpr (G.nbr_subset ..)⟩,
    G,x,fun l => disjoint_left.mp d ((mem_union.mp l).resolve_right o) j,
    fun _ _ _ _ => Iff.rfl,rfl,rfl,t⟩⟩

end A404254Lean.Term25
