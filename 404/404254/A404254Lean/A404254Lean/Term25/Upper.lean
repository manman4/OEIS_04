import A404254Lean.Verifier
import A404254Lean.Mask
import A404254Lean.Ramsey

/-! The order-25 witness. Clique and triangle-free counts are external inputs. -/
namespace A404254Lean.Term25
open Finset Graph Mask
open scoped Classical

def rows : List ℕ := [
  19078892, 9276380, 15961683, 11073747, 12892078,
  982865, 28747823, 17915675, 31398066, 6106295,
  29016757, 1852399, 21225913, 31150712, 4045992,
  23352446, 15102855, 26031461, 7588722, 26373930,
  32272324, 22398029, 28685076, 5973342, 8041921]

def entry (i j : ℕ) := (rows[i]?.getD 0).testBit j

set_option maxHeartbeats 1000000 in
theorem row_check : rows.length = 25 ∧ ∀ i : Fin 25,
    rows[i.val]?.getD 0 < 2^25 ∧ entry i.val i.val = false ∧
    ∀ j : Fin 25, entry i.val j.val = entry j.val i.val := by
  decide +kernel

def witness := fromRows 25 (fun i j => entry i j = true)
  (fun i hi => by exact Bool.eq_false_iff.mp (row_check.2 ⟨i,hi⟩).2.1)
  (fun i hi j hj => iff_of_eq (congrArg (· = true) ((row_check.2 ⟨i,hi⟩).2.2 ⟨j,hj.trans hi⟩)))

theorem witness_adj {i j : ℕ} (hi : i < 25) :
    witness.adj i j ↔ entry i j = true :=
  ⟨fun a => a.2.2,fun h => ⟨hi,bit_range (row_check.2 ⟨i,hi⟩).1 h,h⟩⟩

theorem half_sum (G : Graph) (s : Vertices) :
    (∑ i ∈ s, (G.nbr s i).card) / 2 =
      ∑ i ∈ s, ∑ j ∈ s, if i < j ∧ G.adj i j then 1 else 0 := by
  let f := fun i j : ℕ => if i < j ∧ G.adj i j then 1 else (0 : ℕ)
  have row (i : ℕ) : (G.nbr s i).card =
      (∑ j ∈ s, f i j) + ∑ j ∈ s, f j i := by
    rw [nbr,card_eq_sum_ones,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [f]
    rcases lt_trichotomy i j with h|h|h
    · simp [h,not_lt.mpr h.le]
    · subst j; simp [G.loop]
    · simp [h,not_lt.mpr h.le,show G.adj j i ↔ G.adj i j from flip]
  simp_rw [row]
  rw [sum_add_distrib,show (∑ i ∈ s, ∑ j ∈ s, f j i) = ∑ i ∈ s, ∑ j ∈ s, f i j from sum_comm]
  change _ = ∑ i ∈ s, ∑ j ∈ s, f i j
  omega

noncomputable def count25 (k : ℕ) (p : Vertices → Prop) :=
  ((range 25).powerset.filter (fun s => s.card = k ∧ p s)).card

theorem counted {k : ℕ} {p : Vertices → Prop} :
    0 < count25 k p ↔ someSubset 25 k p := by
  rw [count25,card_pos,someSubset_iff]
  simp only [Finset.Nonempty,mem_filter,mem_powerset]

structure UpperCounts : Prop where
  cliques : count25 5 witness.allPairs = 0
  eight : count25 8 (fun s => ¬witness.anyTriple s) = 841
  nine : count25 9 (fun s => ¬witness.anyTriple s) = 0

theorem upper_of_counts (h : UpperCounts) :
    witness.free (range 25) 5 ∧ witness.b (range 25) = 8 ∧ F 25 ≤ 8 := by
  have f := (verify_five (G:=witness) (n:=25)).mp
    (fun e => (Nat.not_lt_of_ge h.cliques.le) (counted.mpr e))
  have lo := (verify_size (G:=witness) (n:=25) (k:=8)).mp
    (counted.mp (by rw [h.eight]; decide))
  have hi : ¬9 ≤ witness.b (range 25) := fun e =>
    (Nat.not_lt_of_ge h.nine.le) (counted.mpr (verify_size.mpr e))
  have v : witness.b (range 25) = 8 := by omega
  exact ⟨f,v,F_upper (card_range 25) f v.le⟩

end A404254Lean.Term25
