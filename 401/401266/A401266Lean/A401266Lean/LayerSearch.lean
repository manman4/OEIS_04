import A401266Lean.SixteenFloor

/-! Maximum-degree reconstruction of the layers from eight through seventeen points.
The matching pool excludes endpoints already at the prescribed degree. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace Layers
open RowSearch

def cap : ℕ → ℕ
  | 8 => 1
  | 9 => 2
  | 10 => 3
  | 11 => 5
  | 12 => 7
  | 13 => 10
  | 14 => 13
  | 15 => 17
  | 16 => 22
  | 17 => 27
  | _ => 0

theorem cap_step {n : ℕ} (hl : 9 ≤ n) (hu : n ≤ 17) :
    cap (n-1) = cap n * (n-3) / n := by
  have hn : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨
      n = 15 ∨ n = 16 ∨ n = 17 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def mask (V : Points) (H : Family) (d : ℕ) := V.filter (fun z => degree H z < d)

def pool (V : Points) (H : Family) (d : ℕ) := unused H (mask V H d)

inductive Built (b : Policy) : Points → Family → Prop
  | empty {S : Points} (eight : S.card = 8) : Built b S ∅
  | single {S p : Points} (eight : S.card = 8) (hp : p ⊆ S) (three : p.card = 3) :
      Built b S {p}
  | add {S : Points} {B M : Family} {z d : ℕ} (prev : Built b S B) (fresh : z ∉ S)
      (low : ∀ y ∈ S, degree B y ≤ d) (budget : B.card + d ≤ cap (S.card+1))
      (room : 2*d ≤ (mask S B d).card)
      (trial : Emits b true (pool S B d) (targets S B 8) d M) :
      Built b (insert z S) (restore B M z)

theorem eligible (h : System V H) (hx : x ∈ V) (ha : alpha V H ≤ 8)
    (hm : ∀ y ∈ V, degree H y ≤ degree H x) (b : Policy) :
    let S := V.erase x
    let B := restrict H S
    2 * degree H x ≤ (mask S B (degree H x)).card ∧
      Emits b true (pool S B (degree H x)) (targets S B 8) (degree H x) (row H S x) := by
  let S := V.erase x
  let B := restrict H S
  let W := mask S B (degree H x)
  have g := h.row_pairs (notMem_erase x V)
  have sub : (row H S x).biUnion id ⊆ W := by
    intro y hy
    have hs := g.union_sub hy
    exact mem_filter.mpr ⟨hs,((h.max_degree_iff x).mp hm _ hs).2 hy⟩
  have room := card_le_card sub
  rw [g.union_card,show (row H S x).card = _ from h.row_degree x,Nat.mul_comm] at room
  obtain ⟨⟨hs,hd,ht⟩,hc⟩ := (exact_iff b).mp (h.link_emitted ha hx b)
  refine ⟨room,(exact_iff b).mpr ⟨⟨?_,hd,ht⟩,hc⟩⟩
  intro p hp
  obtain ⟨hi,hn⟩ := mem_filter.mp (hs hp)
  exact mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨fun y hy => sub (mem_biUnion.mpr ⟨p,hp,hy⟩),(mem_powersetCard.mp hi).2⟩,hn⟩

end Layers

end A401266Lean
