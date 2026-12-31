import A404254Lean.Term25.Enumeration

/-! The short graph6 format: a column starts just after all shorter columns.
Each character stores six bits, most significant first. -/
namespace A404254Lean.Term25
open Finset Graph Mask
open scoped Classical

def start : ℕ → ℕ
  | 0 => 0
  | j+1 => start j + j

theorem starts : Monotone start :=
  monotone_nat_of_le_succ (fun j => by rw [start]; omega)

theorem earlier_column {i j a b : ℕ} (l : i < j) (h : j < b) :
    start j + i < start b + a := by
  have t := starts (show j + 1 ≤ b from h)
  rw [start] at t
  omega

def stream (G : Graph) (n k : ℕ) :=
  ∃ j < n, ∃ i < j, start j + i = k ∧ G.adj i j

theorem stream_at (G : Graph) {i j n : ℕ} (p : i < j) (q : j < n) :
    stream G n (start j + i) ↔ G.adj i j := by
  refine ⟨?_,fun e => ⟨j,q,i,p,rfl,e⟩⟩
  rintro ⟨b,_,a,l,t,e⟩
  rcases lt_trichotomy j b with h|rfl|h
  · exact (ne_of_lt (earlier_column (a:=a) p h) t.symm).elim
  · exact Nat.add_left_cancel t ▸ e
  exact (ne_of_lt (earlier_column (a:=i) l h) t).elim

theorem graph_six (G : Graph) (n : ℕ) :
    ∃ byte : ℕ → ℕ, (∀ q, 63 ≤ byte q ∧ byte q ≤ 126) ∧
      (∀ k, (byte (k / 6) - 63).testBit (5 - k % 6) = true ↔ stream G n k) ∧
      (∀ k, start n ≤ k → ¬stream G n k) := by
  let chunk := fun q => (range 6).filter fun r => stream G n (6*q + (5-r))
  have ex (q) : ∃ b < 2^6, bits 6 b = chunk q := bit_realize (filter_subset ..)
  choose f h g using ex
  refine ⟨fun q => 63 + f q,fun q => ?_,?_,?_⟩
  · have e : f q < 64 := h q
    change 63 ≤ 63 + f q ∧ 63 + f q ≤ 126
    omega
  · intro k
    have t : 5 - k % 6 < 6 := by omega
    have eq : 6*(k/6) + (5-(5-k%6)) = k := by omega
    have b := bit_mem (i:=5-k%6) (n:=6) (x:=f (k/6))
    rw [g, and_iff_right t] at b
    rw [Nat.add_sub_cancel_left, ← b]
    unfold chunk
    rw [mem_filter,mem_range,and_iff_right t,eq]
  intro k l e
  obtain ⟨j,a,i,p,rfl,_⟩ := e
  have w := earlier_column (a:=0) p a
  omega

theorem append_column (G : Graph) {i j n : ℕ} (p : i < j) (q : j < n) :
    (stream G (n+1) (start j + i) ↔ stream G n (start j + i)) ∧
    (stream G.compl n (start j + i) ↔ ¬stream G n (start j + i)) ∧
      ¬G.compl.adj i i := by
  rw [stream_at G p (show j < n+1 by omega),stream_at G p q,stream_at G.compl p q]
  exact ⟨Iff.rfl,and_iff_right (ne_of_lt p),G.compl.loop i⟩

end A404254Lean.Term25
