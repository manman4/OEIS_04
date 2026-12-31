import A404254Lean.Term25.Columns
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A necessary-condition search: sort vertex indices, not distinct row masks.
At any node only a continuation from the actual configuration is needed. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

variable {S R : Vertices} {k : ℕ} {key : ℕ → ℕ}

inductive Walk (key : ℕ → ℕ) (accept : Vertices → ℕ → Prop) :
    ℕ → Vertices → List ℕ → Prop
  | done (l : ℕ) : Walk key accept l ∅ []
  | take {x l : ℕ} {s : Vertices} {xs : List ℕ} :
      x ∈ s → l ≤ key x → accept s x →
      Walk key accept (key x) (s.erase x) xs → Walk key accept l s (x :: xs)

theorem sorted_walk {accept : Vertices → ℕ → Prop}
    (all : ∀ R ⊆ S, ∀ x ∈ R, (∀ y ∈ R, key x ≤ key y) → accept R x)
    (u : R ⊆ S) (a : ∀ i ∈ R, k ≤ key i) : ∃ xs, Walk key accept k R xs := by
  induction R using Finset.strongInductionOn generalizing k with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with e|h
    · subst R
      exact ⟨_,.done _⟩
    obtain ⟨x,m,l⟩ := exists_min_image R key h
    obtain ⟨xs,p⟩ := ih _ (erase_ssubset m) (Subset.trans (erase_subset ..) u)
      (k:=key x) (fun i mi => l i (mem_erase.mp mi).2)
    exact ⟨_,.take m (a _ m) (all R u x m l) p⟩

theorem Walk.order {accept : Vertices → ℕ → Prop} {xs : List ℕ} (h : Walk key accept k R xs) :
    xs.Nodup ∧ xs.toFinset = R ∧ xs.length = R.card ∧
      (∀ x ∈ xs, k ≤ key x) ∧ xs.Pairwise (fun i j => key i ≤ key j) := by
  induction h with
  | done => simp
  | @take x l s xs m a _ _ ih =>
    obtain ⟨nd,e,n,g,t⟩ := ih
    have o : x ∉ xs := fun i => notMem_erase x s (e ▸ List.mem_toFinset.mpr i)
    refine ⟨List.nodup_cons.mpr ⟨o,nd⟩,?_,?_,?_,List.pairwise_cons.mpr ⟨g,t⟩⟩
    · rw [List.toFinset_cons,e,insert_erase m]
    · rw [List.length_cons,n,card_erase_add_one m]
    intro i p
    rcases List.mem_cons.mp p with rfl|u
    · exact a
    exact a.trans (g i u)

theorem permute_rows (S : Vertices) (key : ℕ → ℕ) :
    ∃ xs : List ℕ, xs.Nodup ∧ xs.toFinset = S ∧ xs.length = S.card ∧
      xs.Pairwise (fun i j => key i ≤ key j) ∧
      ∀ i ∈ S, ∃ p : Fin xs.length, xs[p] = i := by
  obtain ⟨xs,h⟩ := sorted_walk (accept:=fun _ _ => True) (key:=key) (k:=0)
    (fun _ _ _ _ _ => trivial) (Subset.refl S) (fun _ _ => Nat.zero_le _)
  obtain ⟨u,m,l,_,p⟩ := h.order
  refine ⟨xs,u,m,l,p,?_⟩
  intro i t
  rw [← m,List.mem_toFinset] at t
  obtain ⟨j,n,e⟩ := List.mem_iff_getElem.mp t
  exact ⟨⟨j,n⟩,e⟩

theorem walks_required {accept : Vertices → ℕ → Prop}
    (r : ∀ R ⊆ S, ∀ x ∈ R, (∀ y ∈ R, key x ≤ key y) → accept R x)
    (e : ∀ xs, xs.length = S.card → ¬Walk key accept 0 S xs) : False := by
  obtain ⟨xs,h⟩ := sorted_walk r (Subset.refl S) (fun _ _ => Nat.zero_le _)
  exact e xs h.order.2.2.1 h

theorem batches {α : Type} [DecidableEq α] (A : Finset α) (blocks : Finset (Finset α))
    (cover : A = blocks.biUnion id) (hits : α → ℕ) :
    (∑ B ∈ blocks, ∑ i ∈ B, hits i) = 0 ↔ ∀ i ∈ A, hits i = 0 := by
  rw [cover,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h i m
    obtain ⟨B,p,u⟩ := mem_biUnion.mp m
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (h B p) i u
  intro h B p
  exact sum_eq_zero (fun i m => h i (mem_biUnion.mpr ⟨B,p,m⟩))

end A404254Lean.Term25
