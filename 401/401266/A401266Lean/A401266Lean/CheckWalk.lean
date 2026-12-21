import A401266Lean.CheckIntersections
import A401266Lean.RouteReplay

/-! Rebuild a seven-edge matching after choosing the two omitted points. A walk through a triangle or a square can start at the least index in the direction of the smaller neighbor. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace CheckWalk
open SevenRoutes
variable {X S : Points} {M G : Family}

theorem build (m : Candidate T X G M) (sx : X ⊆ T) (ct : T.card = 16) (cx : X.card = 11)
    (pick : Points → ℕ) (choice : ∀ W : Points, W.Nonempty → pick W ∈ W) :
    M.card = 7 ∧ ∃ U ∈ X.powersetCard 2,
      SideLayers.Trace pick true (usable T X G) (T \ U) 7 M ∧
      RowSearch.Hits (targets T G 8) M := by
  have cnt := split_matching m.pairs m.meet m.cover
  have bal := card_filter_add_card_filter_not (s := M) (fun p => p ⊆ X)
  have count := m.count
  have sz := card_sdiff_of_subset sx
  have cm : M.card = 7 := by omega
  have sub := m.pairs.union_sub
  have eq : T \ (T \ M.biUnion id) = M.biUnion id := by
    ext z
    have h : z ∈ M.biUnion id → z ∈ T := fun hz => sub hz
    simp only [mem_sdiff]
    tauto
  refine ⟨cm,T \ M.biUnion id,mem_powersetCard.mpr ⟨?_,?_⟩,?_,m.hits⟩
  · intro i hi
    exact Classical.byContradiction fun no => (mem_sdiff.mp hi).2
      (m.cover (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,no⟩))
  · rw [card_sdiff_of_subset sub,ct,m.pairs.union_card,cm]
  · rw [eq]
    exact SideLayers.reconstruct choice
      ⟨fun p hp _ hi => mem_biUnion.mpr ⟨p,hp,hi⟩,m.pairs.size,m.pairs.sep⟩
      (fun p hp => mem_filter.mpr ⟨m.free hp,m.meet p hp⟩) cm.le (fun _ => rfl)

theorem full_union (r : ℕ → Family) (size : ∀ i ∈ S, (r i).card = 7) :
    (S.biUnion r).card = 7 * S.card ↔ (S : Set ℕ).PairwiseDisjoint r := by
  have sum : (∑ i ∈ S, (r i).card) = 7 * S.card := by
    rw [sum_const_nat size,Nat.mul_comm]
  rw [← sum]
  refine ⟨?_,fun h => card_biUnion h⟩
  intro eq i hi j hj ne
  have sub : r j ⊆ (S.erase i).biUnion r := fun _ hp =>
    mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,hj⟩,hp⟩
  have a := card_biUnion_le (s := S.erase i) (t := r)
  have b := card_union_add_card_inter (r i) ((S.erase i).biUnion r)
  rw [← biUnion_insert,insert_erase hi] at b
  have c := sum_erase_add (S) (fun k => (r k).card) hi
  dsimp only at c
  exact Disjoint.mono_right sub (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))


variable {a b c d : ℕ} {adj : ℕ → ℕ → Prop}

def walk3 (adj : ℕ → ℕ → Prop) (S : Points) :=
  ∃ i j k, S = {i,j,k} ∧ i < j ∧ j < k ∧ adj i j ∧ adj j k ∧ adj k i

def walk4 (adj : ℕ → ℕ → Prop) (S : Points) :=
  ∃ i j k l, S = {i,j,k,l} ∧ i < j ∧ i < k ∧ i < l ∧ j < l ∧ j ≠ k ∧ k ≠ l ∧
    adj i j ∧ adj j k ∧ adj k l ∧ adj l i

theorem triangle (sym : ∀ i j, adj i j → adj j i)
    (ab : adj a b) (bc : adj b c) (ca : adj c a)
    (ne : a ≠ b ∧ b ≠ c ∧ a ≠ c) : walk3 adj {a,b,c} := by
  have turn {i j k : ℕ} (eq : ({a,b,c} : Points) = {i,j,k})
      (low : i < j ∧ i < k) (diff : j ≠ k)
      (ij : adj i j) (jk : adj j k) (ki : adj k i) : walk3 adj {a,b,c} := by
    rcases lt_or_gt_of_ne diff with h|h
    · exact ⟨i,j,k,eq,low.1,h,ij,jk,ki⟩
    · exact ⟨i,k,j,eq.trans (by ext; simp only [mem_insert,mem_singleton]; grind),low.2,h,sym _ _ ki,sym _ _ jk,sym _ _ ij⟩
  by_cases low : a < b ∧ a < c
  · exact turn rfl low ne.2.1 ab bc ca
  by_cases mid : b < c
  · exact turn (by ext; simp only [mem_insert,mem_singleton]; grind) (by omega) ne.2.2.symm bc ca ab
  · exact turn (by ext; simp only [mem_insert,mem_singleton]; grind) (by omega) ne.1 ca ab bc

set_option maxHeartbeats 650000 in
theorem square (sym : ∀ i j, adj i j → adj j i)
    (ab : adj a b) (bc : adj b c) (cd : adj c d) (da : adj d a)
    (ne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) : walk4 adj {a,b,c,d} := by
  have turn {i j k l : ℕ} (eq : ({a,b,c,d} : Points) = {i,j,k,l})
      (low : i < j ∧ i < k ∧ i < l) (diff : j ≠ k ∧ k ≠ l ∧ j ≠ l)
      (ij : adj i j) (jk : adj j k) (kl : adj k l) (li : adj l i) : walk4 adj {a,b,c,d} := by
    rcases lt_or_gt_of_ne diff.2.2 with h|h
    · exact ⟨i,j,k,l,eq,low.1,low.2.1,low.2.2,h,diff.1,diff.2.1,ij,jk,kl,li⟩
    · exact ⟨i,l,k,j,eq.trans (by ext; simp only [mem_insert,mem_singleton]; grind),low.2.2,low.2.1,low.1,h,diff.2.1.symm,
        diff.1.symm,sym _ _ li,sym _ _ kl,sym _ _ jk,sym _ _ ij⟩
  by_cases lo : a < b ∧ a < c ∧ a < d
  · exact turn rfl lo (by omega) ab bc cd da
  by_cases mid : b < c ∧ b < d
  · exact turn (by ext; simp only [mem_insert,mem_singleton]; grind) (by omega) (by omega) bc cd da ab
  by_cases last : c < d
  · exact turn (by ext; simp only [mem_insert,mem_singleton]; grind) (by omega) (by omega) cd da ab bc
  · exact turn (by ext; simp only [mem_insert,mem_singleton]; grind) (by omega) (by omega) da ab bc cd

end CheckWalk

end A401266Lean
