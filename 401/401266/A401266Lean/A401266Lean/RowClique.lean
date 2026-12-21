import A401266Lean.LeastMatching

/-! Clique recursion on row indices. Compatibility is disjointness of sets of pairs, not disjointness of the underlying point sets. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace RowClique
open RowSearch
variable {r : ℕ → Family} {A S : Points} {i j k : ℕ}

def Compatible (r : ℕ → Family) (S : Points) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (r i) (r j)

def earlier (r : ℕ → Family) (A : Points) (i : ℕ) :=
  A.filter (fun j => j < i ∧ Disjoint (r i) (r j))

def Optimum (r : ℕ → Family) (A : Points) (k : ℕ) : Prop :=
  (∃ S ⊆ A, Compatible r S ∧ S.card = k) ∧ ∀ S ⊆ A, Compatible r S → S.card ≤ k

inductive Best (r : ℕ → Family) : Points → ℕ → Prop where
  | empty : Best r ∅ 0
  | split {A i a b} (ia : i ∈ A) (last : ∀ j ∈ A, j ≤ i)
      (skip : Best r (A.erase i) a) (take : Best r (earlier r A i) b) :
      Best r A (max a (1+b))

theorem earlier_sub : earlier r A i ⊆ A.erase i := by
  intro j hj
  obtain ⟨m,lt,_⟩ := mem_filter.mp hj
  exact mem_erase.mpr ⟨lt.ne,m⟩

theorem insert_row (sub : S ⊆ earlier r A i) (ok : Compatible r S) :
    Compatible r (insert i S) := by
  intro x hx y hy ne
  rcases mem_insert.mp hx with rfl|m
  · exact (mem_filter.mp (sub ((mem_insert.mp hy).resolve_left (Ne.symm ne)))).2.2
  rcases mem_insert.mp hy with rfl|n
  · exact (mem_filter.mp (sub m)).2.2.symm
  exact ok _ m _ n ne

theorem Best.sound (t : Best r A k) : Optimum r A k := by
  induction t with
  | empty =>
    refine ⟨⟨∅,Subset.rfl,by simp [Compatible],rfl⟩,fun _ s _ => ?_⟩
    exact card_le_card s
  | @split A i a b ia last _ _ skip take =>
    obtain ⟨⟨P,pa,cp,np⟩,pmax⟩ := skip
    obtain ⟨⟨Q,qa,cq,nq⟩,qmax⟩ := take
    constructor
    · rcases le_total a (1+b) with lo|hi
      · have no : i ∉ Q := fun m => (mem_erase.mp (earlier_sub (qa m))).1 rfl
        exact ⟨insert i Q,insert_subset ia (qa.trans (filter_subset _ _)),insert_row qa cq,
          by rw [card_insert_of_notMem no,nq,max_eq_right lo,Nat.add_comm]⟩
      · exact ⟨P,pa.trans (erase_subset _ _),cp,by rw [np,max_eq_left hi]⟩
    · intro S sa cs
      by_cases m : i ∈ S
      · have sub : S.erase i ⊆ earlier r A i := by
          intro j hj
          obtain ⟨ne,n⟩ := mem_erase.mp hj
          exact mem_filter.mpr ⟨sa n,lt_of_le_of_ne (last j (sa n)) ne,cs _ m _ n ne.symm⟩
        have le := qmax _ sub (fun _ u _ v => cs _ (mem_erase.mp u).2 _ (mem_erase.mp v).2)
        rw [card_erase_of_mem m] at le
        omega
      · have sub : S ⊆ A.erase i := fun j hj => mem_erase.mpr
          ⟨fun e => m (e ▸ hj),sa hj⟩
        exact (pmax _ sub cs).trans (le_max_left _ _)

theorem compute (r : ℕ → Family) (A : Points) : ∃ k, Best r A k := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases e : A = ∅
    · subst A; exact ⟨0,.empty⟩
    have ne := nonempty_iff_ne_empty.mpr e
    have hi := max'_mem A ne
    obtain ⟨a,u⟩ := ih _ (erase_ssubset hi)
    have sub : earlier r A (A.max' ne) ⊂ A :=
      ⟨filter_subset _ _,fun h => (mem_erase.mp (earlier_sub (h hi))).1 rfl⟩
    obtain ⟨b,v⟩ := ih _ sub
    exact ⟨_,.split hi (fun _ m => le_max' A _ m) u v⟩

end RowClique

end A401266Lean
