import A404254Lean.LowerEighteen
import A404254Lean.Undo

/-! Restoration at every search depth, including branches that fail.
A fresh label alone does not rule out edges outside the current vertex set.
We start with the empty graph and track those rows through generation and search. -/
namespace A404254Lean
open Finset
namespace Graph
variable {G J : Graph} {s X : Vertices}

/-- Rows outside the active set are empty. Symmetry also clears the columns. -/
def clearOutside (G : Graph) (s : Vertices) : Prop :=
  ∀ i, i ∉ s → G.unused i

theorem clearOutside.attach (h : G.clearOutside s) (sub : X ⊆ s) (x : ℕ) :
    (G.attach x X).clearOutside (insert x s) := by
  intro i hi
  obtain ⟨ne,off⟩ := not_or.mp (mt mem_insert.mpr hi)
  exact keep_unused (h i off) (Ne.symm ne) (fun m => off (sub m))

theorem eq_of_same_adj (h : ∀ i j, G.adj i j ↔ J.adj i j) : G = J := by
  have e : G.adj = J.adj := funext fun i => funext fun j => propext (h i j)
  cases G
  cases J
  cases e
  rfl

/-- After placing n, a trial at n+1 can be removed without changing any
row of the graph with n in place. Before a trial, early returns do no writes.
Removing n itself restores the parent for the next sibling. -/
def restoresAt (G : Graph) (n : ℕ) (X : Vertices) : Prop :=
  let B := G.attach n X
  G.unused n ∧ B.unused (n+1) ∧ (∀ i, ¬B.adj i (n+1)) ∧
    (∀ Y ⊆ insert 17 (range n), ((B.attach (n+1) Y).attach (n+1) ∅) = B) ∧
    B.attach n ∅ = G

theorem clearOutside.restores {n : ℕ} (h : G.clearOutside (insert 17 (range n)))
    (b : n+1 < 17) (sub : X ⊆ insert 17 (range n)) : G.restoresAt n X := by
  have a := h n (by simp; omega)
  have c := h (n+1) (by simp; omega)
  have off : n+1 ∉ X := fun m => (by simp; omega : n+1 ∉ insert 17 (range n)) (sub m)
  have ne : n ≠ n+1 := by omega
  have u := keep_unused c ne off
  exact ⟨a,u,unused_reverse u,fun Y _ => eq_of_same_adj (trial_undo c ne off Y),
    eq_of_same_adj (attach_undo a X)⟩

/-- Follow every suffix in the search, even if a budget test would skip it.
The remaining count decreases in every child. With at most one vertex left
the search returns without writing a row. -/
def rollbackSafe (H : Vertices) : ℕ → ℕ → Graph → List Vertices → Prop
  | 0,_,_,_ => True
  | 1,_,_,_ => True
  | k+2,n,G,L =>
    let s := insert 17 (range n)
    slot s = n ∧ slot (insert n s) = n+1 ∧
    ∀ pre X tail, L = pre ++ X :: tail →
      G.restoresAt n X ∧
      rollbackSafe H (k+1) (n+1) (G.attach n X)
        (G.nextList s H 17 H.card (k+1) X (X :: tail))

theorem rollback_all {H : Vertices} {k n : ℕ} {L : List Vertices}
    (count : n + k = 17) (h : G.clearOutside (insert 17 (range n)))
    (r : ∀ X ∈ L, G.ready (insert 17 (range n)) 17 H.card X) :
    rollbackSafe H k n G L := by
  induction k generalizing n G L with
  | zero => trivial
  | succ k ih =>
    cases k with
    | zero => trivial
    | succ k =>
      obtain ⟨e,w,_⟩ := center_slots n n le_rfl (by omega)
      have b : n+1 < 17 := by omega
      have q := (center_slots n (n+1) (by omega) b).1
      rw [rollbackSafe]
      refine ⟨e,by rw [w,q],?_⟩
      rintro pre X tail rfl
      have sub := (r X (by simp)).1
      have step := h.attach sub n
      rw [w] at step
      refine ⟨h.restores b sub,ih (by omega) step ?_⟩
      intro Y m
      have a := next_ready m
      rw [e,w] at a
      exact a

end Graph

namespace Candidate
open Graph

theorem level_clear {n : ℕ} {a : Candidate} (ha : a ∈ level (n+1)) :
    a.graph.clearOutside a.vertices := by
  induction n generalizing a with
  | zero =>
    change a ∈ [initial] at ha
    obtain rfl := List.mem_singleton.mp ha
    intro i _ j
    exact id
  | succ n ih =>
    have h := keep_sub ((level (n+1)).flatMap children) a ha
    obtain ⟨b,m,k⟩ := List.mem_flatMap.mp h
    obtain ⟨X,sub,_,rfl⟩ := mem_children.mp k
    exact (ih m).attach sub b.fresh

theorem root_clear {a : Candidate} (ha : a ∈ roots) :
    (a.graph.attach 17 a.vertices).clearOutside (insert 17 a.vertices) := by
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp ha
  exact (level_clear (n:=i+3) m).attach (Subset.refl _) 17

/-- The starting graph and candidate list are exactly those of rootRun.
No assumption on the outcome of the extension search is needed. -/
theorem root_rollback {a : Candidate} (ha : a ∈ roots) :
    let B := a.graph.attach 17 a.vertices
    rollbackSafe a.vertices (17 - a.vertices.card) a.vertices.card B
      (B.initialList a.vertices 17) := by
  intro B
  obtain ⟨e,_,b,_,_⟩ := root_labels ha
  apply rollback_all (by omega)
  · rw [← e]
    exact root_clear ha
  · intro X m
    rw [← e]
    exact (initial_mem.mp m).2.1

end Candidate
end A404254Lean
