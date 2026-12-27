import A404152Lean.Layers
import A404152Lean.Primitive
import A404152Lean.Intervals
import Mathlib.Data.Set.Finite.Lattice

/-! Finiteness of the search output and the bridge from a terminal ray
to the 29-element extension test. -/
namespace A404152Lean.Cone
open Finset
variable {ι : Type} [Fintype ι]

theorem visit_finite (N : Normalizer ι) (F : FilterRule ι) (cs : Groups ι)
    (d : ℕ) (R : Rays ι) : (visit N F cs d R).Finite := by
  classical
  induction d generalizing R with
  | zero => exact Set.finite_empty
  | succ d ih =>
    cases e : select R cs none with
    | none =>
      apply (Set.finite_singleton R).subset
      intro S i
      rw [visit,Set.mem_setOf_eq,e] at i
      exact i.2
    | some b =>
      let t := fun L => visit N F cs d (child N R L)
      have f : (⋃ L ∈ (↑b.toFinset : Set (Row ι)), t L).Finite := by
        apply b.toFinset.finite_toSet.biUnion
        exact fun L _ => ih _
      apply f.subset
      intro S i
      rw [visit,Set.mem_setOf_eq,e] at i
      obtain ⟨_,L,j,_,h⟩ := i
      exact Set.mem_iUnion₂.mpr ⟨L,List.mem_toFinset.mpr j,h⟩

theorem run_finite (N : Normalizer ι) (F : FilterRule ι) (cs : Groups ι)
    {U : Layer ι} (f : U.Finite) : (run N F cs U).Finite := by
  have e : run N F cs U = ⋃ R ∈ U, visit N F cs (dim R + 1) R := by
    ext S; simp [run]
  rw [e]
  exact f.biUnion (fun R _ => visit_finite _ _ _ _ _)

variable {κ : Type} [Fintype κ]

def entries (u : κ → ℤ) : Finset ℤ := univ.image u

theorem scale_entries {m : ℤ} {u v : κ → ℤ} (e : ∀ i, v i = m * u i) :
    scale m (entries u) = entries v := by
  unfold scale entries
  rw [image_image]
  exact image_congr (fun i _ => (e i).symm)

/-- An individual run uses a fixed layout of coordinates. -/
structure Layout where
  Index : Type
  Coord : Type
  [idx : Fintype Index]
  [coord : Fintype Coord]
  read : Index → Row Coord
  output : Layer Coord
  finite : output.Finite

attribute [instance] Layout.idx Layout.coord

def Located (D : Layout) (S : Finset ℤ) : Prop :=
  ∃ x, Represents D.output x ∧ ∃ v, Reads D.read x v ∧ entries v = S

def TerminalTest (D : Layout) : Prop :=
  ∀ R ∈ D.output, ∃ r, R = {r} ∧
    ∃ u, Reads D.read r u ∧ CoprimeEntries u ∧ Rejected (entries u)

theorem terminal_reduction {D : Layout} {S : Finset ℤ} (c : Candidate S)
    (i : Located D S) (t : TerminalTest D) :
    ∃ P, ∃ m : ℤ, 0 < m ∧ scale m P = S ∧ Rejected P := by
  obtain ⟨x,⟨R,j,h⟩,v,b,e⟩ := i
  obtain ⟨r,rfl,u,a,p,k⟩ := t R j
  have nz : x ≠ 0 := by
    intro z
    obtain ⟨w,wS⟩ := card_pos.mp (show 0 < S.card by rw [c.size]; decide)
    have pos := c.pos w wS
    rw [← e] at wS
    obtain ⟨l,_,rfl⟩ := mem_image.mp wS
    have eq := b l
    rw [z,map_zero] at eq
    exact pos.ne (by exact_mod_cast eq)
  obtain ⟨m,hm,mul⟩ := terminal_factor p a b h nz
  exact ⟨entries u,m,hm,(scale_entries mul).trans e,k⟩

/-- Remaining obligation: place each positive candidate into the output
of its corresponding sequence of layers. -/
structure SplitCoverage (E8 O8 E9 : Layout) : Prop where
  even8 : ∀ S, Candidate S → (evens S).card = 8 → Located E8 S
  odd8 : ∀ S, Candidate S → (evens S).card = 7 → Located O8 S
  even9 : ∀ S, Candidate S → (evens S).card = 9 → Located E9 S

theorem coverage_of_splits {E8 O8 E9 : Layout} (cover : SplitCoverage E8 O8 E9)
    (a : TerminalTest E8) (b : TerminalTest O8) (c : TerminalTest E9) : RayCoverage := by
  intro S s
  rcases s.split with p | p | p
  · exact terminal_reduction s (cover.even8 _ s p.1) a
  · exact terminal_reduction s (cover.odd8 _ s p.1) b
  · exact terminal_reduction s (cover.even9 _ s p.1) c

end A404152Lean.Cone
