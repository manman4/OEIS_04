import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! The original sequence, defined using finite homogeneous colour classes. -/
namespace A403114

/-- A set of vertices is a clique or an independent set. -/
def Homogeneous {V : Type*} (G : SimpleGraph V) (s : Set V) : Prop :=
  s.Pairwise G.Adj ∨ s.Pairwise (fun v w => ¬G.Adj v w)

/-- A partition with at most `k` parts, represented by its colour fibres.
Empty fibres can be discarded and are not additional parts of the partition. -/
def Colorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ i, Homogeneous G {v | c v = i}

theorem colorable_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Colorable G (Fintype.card V) := by
  classical
  refine ⟨Fintype.equivFin V, fun i => Or.inr ?_⟩
  intro v hv w hw hne
  exact False.elim (hne ((Fintype.equivFin V).injective (hv.trans hw.symm)))

theorem exists_colorable {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ k, Colorable G k := ⟨_, colorable_card G⟩

noncomputable def cochromaticNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_colorable G)

theorem colorable_cochromaticNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Colorable G (cochromaticNumber G) := by
  classical
  exact Nat.find_spec (exists_colorable G)

theorem cochromaticNumber_le_of_colorable {V : Type*} [Fintype V]
    {k : ℕ} {G : SimpleGraph V} (h : Colorable G k) : cochromaticNumber G ≤ k := by
  classical
  exact Nat.find_min' (exists_colorable G) h

theorem cochromaticNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cochromaticNumber G ≤ Fintype.card V :=
  cochromaticNumber_le_of_colorable (colorable_card G)

/-- The maximum is over every labelled simple graph on `Fin n`.
Relabelling does not change the cochromatic number. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact Finset.univ.sup (fun G : SimpleGraph (Fin n) => cochromaticNumber G)

theorem cochromaticNumber_le_a {n : ℕ} (G : SimpleGraph (Fin n)) :
    cochromaticNumber G ≤ a n := by
  classical
  exact Finset.le_sup (f := fun H => cochromaticNumber H) (Finset.mem_univ G)

theorem a_le_iff {n k : ℕ} : a n ≤ k ↔
    ∀ G : SimpleGraph (Fin n), cochromaticNumber G ≤ k := by
  classical
  simp only [a, Finset.sup_le_iff, Finset.mem_univ, forall_const]

theorem a_le_order (n : ℕ) : a n ≤ n :=
  a_le_iff.mpr fun G => by simpa using cochromaticNumber_le_card G

theorem homogeneous_mono {V : Type*} {G : SimpleGraph V} {s t : Set V}
    (h : Homogeneous G t) (hst : s ⊆ t) : Homogeneous G s := by
  rcases h with h | h
  · exact Or.inl (h.mono hst)
  · exact Or.inr (h.mono hst)

/-- Restricting a homogeneous colouring along an induced embedding. -/
theorem colorable_pullback {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : Function.Injective f)
    (hadj : ∀ u v, G.Adj u v ↔ H.Adj (f u) (f v)) {k : ℕ}
    (h : Colorable H k) : Colorable G k := by
  rcases h with ⟨c, hc⟩
  refine ⟨c ∘ f, fun i => ?_⟩
  rcases hc i with h | h
  · left
    intro v hv w hw hne
    exact (hadj v w).mpr (h hv hw (fun he => hne (hf he)))
  · right
    intro v hv w hw hne hadjvw
    exact h hv hw (fun he => hne (hf he)) ((hadj v w).mp hadjvw)

theorem cochromaticNumber_le_of_embedding {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W) (hf : Function.Injective f)
    (hadj : ∀ u v, G.Adj u v ↔ H.Adj (f u) (f v)) :
    cochromaticNumber G ≤ cochromaticNumber H :=
  cochromaticNumber_le_of_colorable
    (colorable_pullback f hf hadj (colorable_cochromaticNumber H))

theorem cochromaticNumber_equiv {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (hadj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) :
    cochromaticNumber G = cochromaticNumber H := by
  apply Nat.le_antisymm (cochromaticNumber_le_of_embedding e e.injective hadj)
  apply cochromaticNumber_le_of_embedding e.symm e.symm.injective
  intro u v
  simpa using (hadj (e.symm u) (e.symm v)).symm

end A403114
