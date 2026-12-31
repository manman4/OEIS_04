import A404254Lean.Term25.RunProof

namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

/-- Collect terminal index lists, using the empty list as the one
successful continuation at a valid leaf. This is a specification of
paths supported by a placement, not a re-execution of the C++ solver. -/
noncomputable def leaves (key : ℕ → ℕ) (ok : ℕ → ℕ → Prop) (trim : CutAt)
    (node : Vertices → Prop) (step : Vertices → ℕ → Prop) :
    ℕ → Vertices → Vertices → Finset (List ℕ)
  | 0, _, R => if node R ∧ R = ∅ then {[]} else ∅
  | d+1, P, R =>
    let live := P.filter (trim R)
    (R.filter fun i => node R ∧ step R i ∧ key i ∈ live).biUnion fun i =>
      (leaves key ok trim node step d
        (live.filter fun j => key i ≤ j ∧ ok (key i) j) (R.erase i)).image (List.cons (key i))

variable {key : ℕ → ℕ} {node : Vertices → Prop} {step : Vertices → ℕ → Prop}
  {R P : Vertices} {ok : ℕ → ℕ → Prop} {trim : CutAt}

theorem BranchRun.leaf {xs : List ℕ} (w : BranchRun key ok trim node step P R xs) :
    xs.map key ∈ leaves key ok trim node step xs.length P R := by
  induction w with
  | done _ h => simp [leaves,h]
  | @take i pool S tail m h a j _ ih =>
    rw [List.length_cons,leaves,List.map_cons]
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨m,h,a,j⟩,mem_image.mpr ⟨_,ih,rfl⟩⟩

/-- Only the completed list matters. For early-exit modes an empty list
means the full scan returned failure, never that a prefix was unfinished. -/
structure RunLog where
  diagnostics : List ℕ
  completed : Finset (List ℕ)

def Excluded (S : Finset (List ℕ)) :=
  ∃ log : RunLog, S ⊆ log.completed ∧ log.completed.card = 0

theorem Excluded.reject {S : Finset (List ℕ)} (e : Excluded S) {x} (m : x ∈ S) : False := by
  obtain ⟨log,h,z⟩ := e
  exact (Nat.ne_of_gt (card_pos.mpr ⟨_,h m⟩)) z

def NoRun (key : ℕ → ℕ) (node : Vertices → Prop) (step : Vertices → ℕ → Prop)
    (R : Vertices) :=
  ∃ (pool : Vertices) (ok : ℕ → ℕ → Prop) (trim : CutAt),
    (∀ i ∈ R, key i ∈ pool) ∧
    (∀ i ∈ R, ∀ j ∈ R, i ≠ j → ok (key i) (key j)) ∧
    (∀ Q ⊆ R, node Q → ∀ i ∈ Q, trim Q (key i)) ∧
    Excluded (leaves key ok trim node step R.card pool R)

theorem NoRun.reject (n : NoRun key node step R) : ¬Retained key node step R := by
  obtain ⟨pool,ok,trim,i,p,c,z⟩ := n
  intro r
  obtain ⟨xs,k,path⟩ := r pool ok trim i p c
  rw [← k] at z
  exact z.reject path.leaf

end A404254Lean.Term25
