import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Lattice.Fold

/-! Finite graphs use distinct natural numbers as labels. Only adjacency inside
the specified vertex set matters. Non-neighbours exclude the vertex itself. -/
namespace A404254Lean
open Finset
open scoped Classical
noncomputable section

abbrev Vertices := Finset ℕ

structure Graph where
  adj : ℕ → ℕ → Prop
  symm : ∀ {i j}, adj i j → adj j i
  loop : ∀ i, ¬adj i i

namespace Graph
variable (G : Graph) (s : Vertices)

def clique : Prop := ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → G.adj i j
def indep : Prop := ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → ¬G.adj i j
def free (k : ℕ) : Prop := ∀ t ⊆ s, G.clique t → t.card < k
def alphaLE (k : ℕ) : Prop := ∀ t ⊆ s, G.indep t → t.card ≤ k
def tri : Prop := ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, G.adj i j ∧ G.adj i k ∧ G.adj j k
def hits (k : ℕ) : Prop := ∀ t ⊆ s, t.card = k → G.tri t
def nbr (i : ℕ) := s.filter (G.adj i)
def miss (i : ℕ) := s.filter (fun j => j ≠ i ∧ ¬G.adj i j)

def compl : Graph where
  adj i j := i ≠ j ∧ ¬G.adj i j
  symm h := ⟨Ne.symm h.1, fun e => h.2 (G.symm e)⟩
  loop _ h := h.1 rfl

def empty : Graph where
  adj _ _ := False
  symm h := h
  loop _ h := h

def b := (s.powerset.filter fun t => ¬G.tri t).sup Finset.card

variable {G s} {t : Vertices} {k : ℕ}
theorem ne {i j} (h : G.adj i j) : i ≠ j := by
  intro e
  subst j
  exact G.loop i h

theorem tri_mono (h : s ⊆ t) (a : G.tri s) : G.tri t := by
  obtain ⟨i,hi,j,hj,l,hl,e⟩ := a
  exact ⟨i,h hi,j,h hj,l,h hl,e⟩

theorem clique_sub (h : t ⊆ s) (c : G.clique s) : G.clique t :=
  fun _ hi _ hj => c (h hi) (h hj)
theorem indep_sub (h : t ⊆ s) (c : G.indep s) : G.indep t :=
  fun _ hi _ hj => c (h hi) (h hj)
theorem free_sub (h : t ⊆ s) (c : G.free s k) : G.free t k :=
  fun _ ht => c _ (Subset.trans ht h)
theorem alpha_sub (h : t ⊆ s) (c : G.alphaLE s k) : G.alphaLE t k :=
  fun _ ht => c _ (Subset.trans ht h)
theorem hits_sub (h : t ⊆ s) (c : G.hits s k) : G.hits t k :=
  fun _ ht => c _ (Subset.trans ht h)

theorem clique_compl_iff : G.compl.clique s ↔ G.indep s := by
  constructor
  · intro c i hi j hj e
    exact (c hi hj (ne e)).2 e
  · exact fun c _ hi _ hj n => ⟨n,c hi hj⟩

theorem indep_compl_iff : G.compl.indep s ↔ G.clique s := by
  constructor
  · intro c i hi j hj n
    exact Classical.byContradiction fun a => c hi hj ⟨n,a⟩
  · exact fun c _ hi _ hj e => e.2 (c hi hj e.1)

theorem card_le_b (h : t ⊆ s) (a : ¬ G.tri t) : t.card ≤ G.b s :=
  le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr h,a⟩)

theorem b_le_iff : G.b s ≤ k ↔ ∀ u ⊆ s, ¬G.tri u → u.card ≤ k := by
  simp [b]

theorem b_le_card (G : Graph) (s : Vertices) : G.b s ≤ s.card :=
  b_le_iff.mpr fun _ h _ => card_le_card h

theorem b_attained (G : Graph) (s : Vertices) :
    ∃ u ⊆ s, ¬ G.tri u ∧ u.card = G.b s := by
  have h : (s.powerset.filter fun t => ¬G.tri t).Nonempty :=
    ⟨∅,by simp [tri]⟩
  obtain ⟨u,hu,e⟩ := exists_mem_eq_sup _ h Finset.card
  exact ⟨u,mem_powerset.mp (mem_filter.mp hu).1,(mem_filter.mp hu).2,e.symm⟩

theorem b_mono (G : Graph) (h : t ⊆ s) : G.b t ≤ G.b s :=
  b_le_iff.mpr fun _ hu => card_le_b (Subset.trans hu h)

theorem hits_iff : G.hits s k ↔ G.b s < k := by
  constructor
  · intro p
    obtain ⟨u,hu,a,e⟩ := G.b_attained s
    by_contra! h
    obtain ⟨v,hv,hc⟩ := exists_subset_card_eq (s := u) (n := k) (by omega)
    exact a (tri_mono hv (p v (Subset.trans hv hu) hc))
  · intro h u hu hc
    by_contra a
    have := card_le_b hu a
    omega

theorem free_iff : G.free s k ↔ ¬ ∃ t ⊆ s, t.card = k ∧ G.clique t := by
  constructor
  · rintro h ⟨u,hu,hk,c⟩
    exact (h u hu c).ne hk
  · intro h u hu c
    by_contra! e
    obtain ⟨v,hv,hc⟩ := exists_subset_card_eq e
    exact h ⟨v,Subset.trans hv hu,hc,clique_sub hv c⟩

end Graph
open Graph

def Realized (n k : ℕ) : Prop :=
  ∃ (G : Graph) (s : Vertices), s.card = n ∧ G.free s 5 ∧ G.b s = k

theorem realizable (n : ℕ) : ∃ k, Realized n k := by
  refine ⟨_,Graph.empty,range n,card_range n,?_,rfl⟩
  intro t _ c
  have h : t.card ≤ 1 := card_le_one.mpr fun i hi j hj => by
    by_contra e
    exact c hi hj e
  omega

def F (n : ℕ) := Nat.find (realizable n)

theorem F_attained (n : ℕ) : Realized n (F n) := Nat.find_spec (realizable n)

theorem F_upper {n k : ℕ} {G : Graph} {s : Vertices}
    (hs : s.card = n) (a : G.free s 5) (h : G.b s ≤ k) : F n ≤ k :=
  le_trans (Nat.find_min' (realizable n) ⟨G,s,hs,a,rfl⟩) h

theorem F_lower_iff {n k : ℕ} :
    k ≤ F n ↔ ∀ (G : Graph) (s : Vertices), s.card = n → G.free s 5 → ¬G.hits s k := by
  constructor
  · intro h G s hs a p
    exact (hits_iff.mp p).not_ge (le_trans h (F_upper hs a le_rfl))
  · intro h
    obtain ⟨G,s,hs,a,e⟩ := F_attained n
    rw [← e]
    exact le_of_not_gt fun p => h G s hs a (hits_iff.mpr p)

theorem F_mono {m n : ℕ} (h : m ≤ n) : F m ≤ F n := by
  obtain ⟨G,s,hs,a,e⟩ := F_attained n
  obtain ⟨t,ht,hm⟩ := exists_subset_card_eq (s := s) (n := m) (by omega)
  exact F_upper hm (free_sub ht a) ((G.b_mono ht).trans_eq e)

theorem squeeze {l i r k : ℕ} (hl : k ≤ F l) (hr : F r ≤ k)
    (li : l ≤ i) (ir : i ≤ r) : F i = k :=
  le_antisymm ((F_mono ir).trans hr) (hl.trans (F_mono li))

end
end A404254Lean
