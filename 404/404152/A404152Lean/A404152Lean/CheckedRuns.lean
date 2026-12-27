import A404152Lean.ExtensionScan
import A404152Lean.PrimitiveRuns
import A404152Lean.MaskChecks
import A404152Lean.StageMasks

/-! Finite inputs for the concrete order and gcd normalization.
The terminal checks do not assume primitivity or a bound for arbitrary sets. -/
namespace A404152Lean.Cone
open Finset

def CheckLayer (D : Stage) : Prop :=
  ∀ R ∈ D.output, ∃ r, R = {r} ∧ ∃ u, Reads D.read r u ∧
    ScanReject ((entries u).sort (· ≤ ·))

theorem terminal_of_check {D : Stage} (p : D.PrimitiveOutput) (c : CheckLayer D) :
    TerminalTest D.layout := by
  intro R i
  obtain ⟨r,e,u,a,s⟩ := c R i
  obtain ⟨v,b,_,g⟩ := p R i r (by rw [e]; exact Set.mem_singleton _)
  have eq : u = v := by
    funext j
    exact_mod_cast (a j).symm.trans (b j)
  subst v
  exact ⟨r,e,u,a,g,by simpa using s.rejected⟩

/-- Three empty outputs followed by three extension checks, in program order. -/
structure RunChecks : Prop where
  six : single (gcdPolicy _ cumulative) (unrestricted _) (∅ : Finset (Fin 6)) 4 = ∅
  ten : single (gcdPolicy _ cumulative) (unrestricted _) (∅ : Finset (Fin 10)) 5 = ∅
  nine : single (gcdPolicy _ cumulative) (allOddRule 9) univ 6 = ∅
  even8 : CheckLayer (series gcdPolicy 8 false 7)
  odd8 : CheckLayer (series gcdPolicy 8 true 7)
  even9 : CheckLayer (series gcdPolicy 9 false 6)

theorem RunChecks.singles (r : RunChecks) : SingleChecks :=
  ⟨⟨_,r.six⟩,⟨_,r.ten⟩,⟨_,r.nine⟩⟩

theorem RunChecks.splits (r : RunChecks) : SplitChecks gcdPolicy :=
  ⟨terminal_of_check (series_generators 8 false 7) r.even8,
   terminal_of_check (series_generators 8 true 7) r.odd8,
   terminal_of_check (series_generators 9 false 6) r.even9⟩

theorem RunChecks.lower (r : RunChecks) : 4 ≤ h 12 ∧ 5 ≤ h 20 ∧ 6 ≤ h 30 := by
  obtain ⟨six,ten,nine⟩ := r.singles.bounds
  exact ⟨lower_twelve six,lower_twenty ten,lower_thirty_of_rays ten nine r.splits.coverage⟩

theorem checked_output (r : RunChecks) (u : Mask.Checks) {i : ℕ} (a : 1 ≤ i) (b : i ≤ 43) :
    h i = value i :=
  Mask.output_of_masks r.singles r.splits u a b

theorem checked_terms (r : RunChecks) (u : Mask.Checks) :
    [h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,h 10,h 11,
     h 12,h 13,h 14,h 15,h 16,h 17,h 18,h 19,h 20,h 21,h 22,
     h 23,h 24,h 25,h 26,h 27,h 28,h 29,h 30,h 31,h 32,h 33,
     h 34,h 35,h 36,h 37,h 38,h 39,h 40,h 41,h 42,h 43] =
    [1,1,2,2,2,3,3,3,3,3,3,
     4,4,4,4,4,4,4,4,5,5,5,
     5,5,5,5,5,5,5,6,6,6,6,
     6,6,6,6,6,6,6,6,6,6] :=
  terms_of_runs r.singles r.splits (Mask.checks_iff.mp u)

end A404152Lean.Cone
