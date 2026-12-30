import A404254Lean.IsoSearch
import A404254Lean.ExtendTests

/-! Keep one representative per class. The input list may have any order. -/
namespace A404254Lean
open Graph Finset
open scoped Classical
noncomputable section

structure Candidate where
  graph : Graph
  vertices : Vertices

namespace Candidate
variable {x y : Candidate} {L : List Candidate}

def equivGraph (x y : Candidate) :=
  iso x.graph y.graph x.vertices y.vertices

def valid (n : ℕ) (x : Candidate) :=
  x.vertices.card = n ∧ x.graph.admissible x.vertices

theorem reflexive (x : Candidate) : equivGraph x x := iso_self ..

theorem key_match_iff {a b : List ℕ} (ka : x.graph.sortedKey x.vertices a)
    (kb : y.graph.sortedKey y.vertices b) :
    (a = b ∧ ∃ f, matchSearch x.graph y.graph x.vertices y.vertices x.vertices.card ∅ f)
      ↔ equivGraph x y := by
  rw [matchSearch_iff]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨f,r,e⟩ := h
  exact r.same_key ka (e.symm ▸ kb)

def keep : List Candidate → List Candidate
  | [] => []
  | x :: xs =>
    let ys := keep xs
    if ∃ y ∈ ys, equivGraph x y then ys else x :: ys

theorem keep_sub (L : List Candidate) : ∀ x ∈ keep L, x ∈ L := by
  induction L with
  | nil => simp [keep]
  | cons a l ih =>
    intro x h
    rw [keep] at h
    split at h
    · exact List.mem_cons_of_mem a (ih x h)
    · exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (ih x))

theorem keep_complete (hx : x ∈ L) : ∃ y ∈ keep L, equivGraph x y := by
  induction L with
  | nil => simp at hx
  | cons a l ih =>
    rw [keep]
    split
    · rename_i h
      rcases List.mem_cons.mp hx with rfl|m
      · exact h
      · exact ih m
    · rcases List.mem_cons.mp hx with rfl|m
      · exact ⟨x,List.mem_cons_self,reflexive x⟩
      · obtain ⟨y,hy,e⟩ := ih m
        exact ⟨y,List.mem_cons_of_mem a hy,e⟩

theorem keep_unique (L : List Candidate) :
    (keep L).Pairwise (fun a b => ¬equivGraph a b) := by
  induction L with
  | nil => simp [keep]
  | cons a l ih =>
    rw [keep]
    split
    · exact ih
    · rename_i h
      exact List.pairwise_cons.mpr ⟨fun y hy e => h ⟨y,hy,e⟩,ih⟩

def represents (n : ℕ) (L : List Candidate) : Prop :=
  (∀ x ∈ L, valid n x) ∧
  (∀ x, valid n x → ∃ y ∈ L, equivGraph x y) ∧
  L.Pairwise (fun a b => ¬equivGraph a b)

theorem keep_represents {n : ℕ} (a : ∀ x ∈ L, valid n x)
    (b : ∀ x, valid n x → ∃ y ∈ L, equivGraph x y) : represents n (keep L) := by
  refine ⟨fun x hx => a _ (keep_sub L x hx),?_,keep_unique L⟩
  intro x hx
  obtain ⟨y,hy,e⟩ := b x hx
  obtain ⟨z,hz,d⟩ := keep_complete hy
  exact ⟨z,hz,iso_trans e d⟩

end Candidate
end
end A404254Lean
