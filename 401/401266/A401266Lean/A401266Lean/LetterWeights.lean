import A401266Lean.LetterEdges
import A401266Lean.LetterMaps

/-! Indicator variables for the four-letter system. The three parts of the
weight are evaluated separately, so each sum retains its geometric meaning. -/

namespace A401266Lean.FourLetters
open Finset

def mark (S : Points) (x : ℕ) : ℕ := if x ∈ S then 1 else 0

def vertices (w : ℕ → ℕ) := w 0 + w 1 + w 2 + w 3
def edges (w : ℕ → ℕ) := w (edge 0 1) + w (edge 0 2) + w (edge 0 3) + w (edge 1 2) + w (edge 1 3) + w (edge 2 3)
def arrows (w : ℕ → ℕ) :=
  (w (arr 0 1) + w (arr 0 2) + w (arr 0 3)) +
  (w (arr 1 0) + w (arr 1 2) + w (arr 1 3)) +
  (w (arr 2 0) + w (arr 2 1) + w (arr 2 3)) +
  (w (arr 3 0) + w (arr 3 1) + w (arr 3 2))

theorem mark_one (S : Points) (x : ℕ) : mark S x ≤ 1 := by
  unfold mark
  split <;> decide

theorem mark_block {S : Points} (hf : Free blocks S) (x y z : ℕ)
    (ht : ({x,y,z} : Points) ∈ blocks) : mark S x + mark S y + mark S z ≤ 2 := by
  have h : x ∈ S → y ∈ S → z ∈ S → False :=
    fun hx hy hz => hf _ ht (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
  unfold mark
  split_ifs <;> grind only

theorem mark_sum (S T : Points) : (T ∩ S).card = ∑ x ∈ T, mark S x := by
  rw [show T ∩ S = T.filter (· ∈ S) by ext; simp]
  unfold mark
  rw [← sum_filter]
  simp

theorem card_vertices (S : Points) : (I ∩ S).card =
    vertices (mark S) := by
  unfold vertices
  rw [mark_sum, show I = {0,1,2,3} from by decide +kernel]
  simp [add_assoc]

theorem card_edges (S : Points) : (E ∩ S).card =
    edges (mark S) := by
  unfold edges
  rw [mark_sum, show E = {(edge 0 1),(edge 0 2),(edge 0 3),(edge 1 2),(edge 1 3),(edge 2 3)} from by decide +kernel]
  simp [edge,add_assoc]

theorem card_r0 (S : Points) : r S 0 =
    mark S (arr 0 1) + mark S (arr 0 2) + mark S (arr 0 3) := by
  unfold r
  rw [mark_sum, show outgoing 0 = {(arr 0 1),(arr 0 2),(arr 0 3)} from by decide +kernel]
  simp [arr,add_assoc]

theorem card_r1 (S : Points) : r S 1 =
    mark S (arr 1 0) + mark S (arr 1 2) + mark S (arr 1 3) := by
  unfold r
  rw [mark_sum, show outgoing 1 = {(arr 1 0),(arr 1 2),(arr 1 3)} from by decide +kernel]
  simp [arr,add_assoc]

theorem card_r2 (S : Points) : r S 2 =
    mark S (arr 2 0) + mark S (arr 2 1) + mark S (arr 2 3) := by
  unfold r
  rw [mark_sum, show outgoing 2 = {(arr 2 0),(arr 2 1),(arr 2 3)} from by decide +kernel]
  simp [arr,add_assoc]

theorem card_r3 (S : Points) : r S 3 =
    mark S (arr 3 0) + mark S (arr 3 1) + mark S (arr 3 2) := by
  unfold r
  rw [mark_sum, show outgoing 3 = {(arr 3 0),(arr 3 1),(arr 3 2)} from by decide +kernel]
  simp [arr,add_assoc]

theorem card_arrows (S : Points) : (D ∩ S).card = arrows (mark S) := by
  rw [(degree_sums S).1,show I = {0,1,2,3} from by decide]
  simp [card_r0,card_r1,card_r2,card_r3,arrows,add_assoc]

theorem weight_eq {S : Points} (hs : S ⊆ V) :
    S.card = vertices (mark S) + edges (mark S) + arrows (mark S) := by
  rw [size_split hs,card_vertices,card_edges,card_arrows]

end A401266Lean.FourLetters
