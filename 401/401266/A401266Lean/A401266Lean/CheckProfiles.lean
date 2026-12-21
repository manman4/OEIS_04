import A401266Lean.CheckWalk
import A401266Lean.TenModel

/-! The label multiset records the unused capacities. Removing a label for the next pair is equivalent to enumerating distinct permutations and rejecting repeats at a shared endpoint. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace CheckProfiles
open TenModel

abbrev Slots := List (Points × ℕ)
def labels (a : Slots) := a.map Prod.snd
def apart (a b : Points × ℕ) := a.2 = b.2 → Disjoint a.1 b.1
def legal (a : Slots) := a.Pairwise apart

inductive Fill : List ℕ → Slots → Prop where
  | done : Fill [] []
  | pick {pool : List ℕ} {a : Slots} {z : Points × ℕ}
      (can : z.2 ∈ pool) (unused : ∀ w ∈ a, apart z w)
      (tail : Fill (pool.erase z.2) a) : Fill pool (z :: a)

theorem fill_iff (pool : List ℕ) (a : Slots) :
    Fill pool a ↔ legal a ∧ (labels a).Perm pool := by
  induction a generalizing pool with
  | nil =>
    constructor
    · intro g; cases g; exact ⟨List.Pairwise.nil,List.Perm.refl _⟩
    · rintro ⟨_,perm⟩
      have eq : pool = [] := List.eq_nil_of_length_eq_zero perm.length_eq.symm
      subst pool; exact .done
  | cons z a ih =>
    rw [legal,List.pairwise_cons]
    constructor
    · intro g
      cases g with
      | pick can away next =>
        obtain ⟨lg,perm⟩ := (ih _).mp next
        exact ⟨⟨away,lg⟩,(perm.cons z.2).trans (List.perm_cons_erase can).symm⟩
    · rintro ⟨⟨away,lg⟩,perm⟩
      have can : z.2 ∈ pool := perm.mem_iff.mp (by simp [labels])
      exact .pick can away ((ih _).mpr ⟨lg,(perm.trans (List.perm_cons_erase can)).cons_inv⟩)

theorem counts (pool : List ℕ) (a : Slots) :
    Fill pool a ↔ legal a ∧ ∀ i, (labels a).count i = pool.count i := by
  rw [fill_iff,List.perm_iff_count]

def move (f : ℕ → ℕ) (z : Points × ℕ) := (z.1,f z.2)

theorem relabel (e : Equiv.Perm ℕ) (pool : List ℕ) (a : Slots) :
    Fill (pool.map e) (a.map (move e)) ↔ Fill pool a := by
  have eq : labels (a.map (move e)) = (labels a).map e := by simp [labels,List.map_map,move,Function.comp_def]
  have perm : ((labels a).map e).Perm (pool.map e) ↔ (labels a).Perm pool := by
    refine ⟨fun p => ?_,fun p => p.map e⟩
    simpa [List.map_map,Function.comp_def] using p.map e.symm
  rw [fill_iff,fill_iff,eq,perm,legal,legal,List.pairwise_map]
  simp [move,apart]
  exact fun _ => Iff.rfl

theorem position_counts :
    (∀ p ∈ holes, p.card = 2) ∧
    (outer.filter (fun j => ∀ t ∈ blocks, ¬ ({0,j} : Points) ⊆ t)).card = 8 ∧
    (outer.filter (fun j => ∀ t ∈ blocks, ¬ ({1,j} : Points) ⊆ t)).card = 6 := by
  rw [positions.1,positions.2.1,positions.2.2]
  decide +kernel

theorem totals (ways : Points → ℕ) (all : ℕ) :
    (∑ p ∈ holes, ∑ _i ∈ p, ways p) = 2 * (∑ p ∈ holes, ways p) ∧
    (∑ _i ∈ outer, all) = 8 * all ∧
    (∑ _i ∈ outer \ {8,10}, all) = 6 * all := by
  refine ⟨?_,?_,?_⟩
  · rw [Nat.two_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [sum_const_nat (m := ways p) (by intros; rfl),position_counts.1 p hp,Nat.two_mul]
  · rw [sum_const_nat (m := all) (by intros; rfl),show outer.card = 8 by decide]
  · rw [sum_const_nat (m := all) (by intros; rfl),positions.2.2]

end CheckProfiles

end A401266Lean
