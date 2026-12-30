import A404254Lean.RootCriterion
import A404254Lean.Grow
import A404254Lean.Intervals

/-! The two external checks: exhaustion at level thirteen and failure of
the finite extension search for each generated root. No class count is assumed. -/
namespace A404254Lean.Candidate
open Graph Finset
open scoped Classical

theorem level_range {n : ℕ} {x : Candidate} (a : x ∈ level (n+1)) :
    x.vertices = range (n+1) := by
  induction n generalizing x with
  | zero =>
    change x ∈ [initial] at a
    obtain rfl := List.mem_singleton.mp a
    simp [initial]
  | succ n ih =>
    have h := keep_sub ((level (n+1)).flatMap children) x a
    obtain ⟨y,m,k⟩ := List.mem_flatMap.mp h
    obtain ⟨X,_,_,rfl⟩ := mem_children.mp k
    have e := ih m
    have z : y.fresh = n+1 := by simp [fresh,e]
    change insert y.fresh y.vertices = _
    rw [z,e,← range_add_one]

theorem root_labels {x : Candidate} (a : x ∈ roots) :
    x.vertices = range x.vertices.card ∧ 4 ≤ x.vertices.card ∧ x.vertices.card ≤ 12 ∧
      17 ∉ x.vertices ∧ x.graph.admissible x.vertices := by
  obtain ⟨i,m,b⟩ := List.mem_flatMap.mp a
  have q := mem_range.mp m
  obtain ⟨_,ad⟩ := (all_levels (i+3)).1 x b
  refine ⟨?_,?_,?_,?_,ad⟩ <;> rw [level_range (n:=i+3) b] <;> simp <;> omega

theorem dispatch {n : ℕ} {done : List ℕ} {P : ℕ → Prop}
    (a : done.Nodup) (b : ∀ i ∈ done, i < n) (c : done.length = n)
    (d : ∀ i ∈ done, P i) : ∀ i, i < n → P i := by
  have sub : done.toFinset ⊆ range n := fun i h => mem_range.mpr (b i (List.mem_toFinset.mp h))
  have e := eq_of_subset_of_card_le sub (by rw [card_range,List.toFinset_card_of_nodup a,c])
  intro i hi
  exact d i (List.mem_toFinset.mp (by rw [e]; exact mem_range.mpr hi))

def exhausted (L : List Candidate) : Prop :=
  ∀ x ∈ L, ¬x.graph.rootRun x.vertices 17

theorem dispatch_roots {done : List ℕ} {L : List Candidate}
    (a : done.Nodup) (b : ∀ i ∈ done, i < L.length) (c : done.length = L.length)
    (d : ∀ i, ∀ h : i ∈ done, ¬(L[i]'(b i h)).graph.rootRun (L[i]'(b i h)).vertices 17) :
    exhausted L := by
  have jobs : ∀ i, i < L.length → ∀ m : i < L.length, ¬L[i].graph.rootRun L[i].vertices 17 :=
    dispatch (P:=fun i => ∀ m : i < L.length, ¬L[i].graph.rootRun L[i].vertices 17)
      a b c (fun i h _ => d i h)
  intro x hx
  obtain ⟨i,m,rfl⟩ := List.mem_iff_getElem.mp hx
  exact jobs i m m

end A404254Lean.Candidate

namespace A404254Lean
open Graph Candidate Finset

theorem lower_eighteen (empty13 : level 13 = []) (checked : exhausted roots) :
    7 ≤ F 18 := by
  apply F_lower_iff.mpr
  intro G s c f p
  obtain ⟨v,m,d⟩ := exists_max_image s (fun i => (G.nbr s i).card) (card_pos.mp (by omega))
  have a : G.fit s (G.nbr s v).card :=
    ⟨⟨f,alpha_three f p c.ge,p⟩,d⟩
  obtain ⟨x,h,r⟩ := root_coverage empty13 c f p m
  obtain ⟨_,_,n,z,_⟩ := root_labels h
  exact checked x h ((root_criterion x.graph z (by omega)).mpr ⟨G,s,v,c,m,a,r⟩)

theorem first_twenty_one (empty13 : level 13 = []) (checked : exhausted roots) :
    ((List.range 21).map fun i => F (i+1)) =
      [1,2,2,2,3,4,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7] :=
  first_twenty_one_of_lower (lower_eighteen empty13 checked)

end A404254Lean
