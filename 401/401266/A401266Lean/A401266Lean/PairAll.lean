import A401266Lean.SideVisit
import A401266Lean.LeastMatching

/-! Enumerate perfect matchings on the free points. Every least free point is paired, so no skip branch is needed. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LeastMatching
open RowSearch
variable {E M : Family}

inductive PairAll (E : Family) : Points → Family → Prop where
  | done : PairAll E ∅ ∅
  | step {V M x y} (hx : x ∈ V) (lo : ∀ z ∈ V, x ≤ z)
      (hy : y ∈ V.erase x) (ok : ({x,y} : Points) ∈ E)
      (child : PairAll E ((V.erase x).erase y) M) : PairAll E V (insert {x,y} M)

theorem PairAll.sound (v : PairAll E V M) :
    Visit E V ∅ M ∧ M.biUnion id = V := by
  induction v with
  | done => exact ⟨.done,by simp⟩
  | @step V M x y hx lo hy ok _ ih =>
    refine ⟨.pair hx lo (by simp [Hits]) hy ok (by simpa [rest] using ih.1),?_⟩
    obtain ⟨ne,yv⟩ := mem_erase.mp hy
    rw [biUnion_insert,ih.2]
    ext z
    simp only [id_eq,mem_union,mem_insert,mem_singleton,mem_erase]
    grind

theorem perfect (m : PairsOn V M) (full : M.biUnion id = V) (sub : M ⊆ E) :
    PairAll E V M := by
  induction V using Finset.strongInductionOn generalizing M with
  | _ V ih =>
    by_cases empty : V = ∅
    · have me : M = ∅ := (SideLayers.visit m sub (le_refl M.card)).1 (.inl empty)
      subst V M
      exact .done
    have pos := nonempty_iff_ne_empty.mpr empty
    let x := V.min' pos
    have hx : x ∈ V := min'_mem _ pos
    have xin : x ∈ M.biUnion id := by rwa [full]
    have pm : 0 < M.card := card_pos.mpr (by
      obtain ⟨p,hp,_⟩ := mem_biUnion.mp xin
      exact ⟨p,hp⟩)
    obtain ⟨y,hy,ok,hp,rem,_,sub',recov⟩ :=
      ((SideLayers.visit m sub (le_refl M.card)).2 _ hx pm).resolve_left (fun no => no.1 xin)
    have eq : (M.erase {x,y}).biUnion id = (V.erase x).erase y := by
      refine Subset.antisymm rem.union_sub ?_
      intro z hz
      obtain ⟨ny,hz'⟩ := mem_erase.mp hz
      obtain ⟨nx,zv⟩ := mem_erase.mp hz'
      rw [← full] at zv
      obtain ⟨q,hq,zq⟩ := mem_biUnion.mp zv
      exact mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨by
        rintro rfl; exact (show z ∉ ({x,y} : Points) by simp [nx,ny]) zq,hq⟩,zq⟩
    rw [← recov]
    exact .step hx (fun _ hz => min'_le _ _ hz) hy ok
      (ih _ ((erase_ssubset hy).trans (erase_ssubset hx)) rem eq sub')

end LeastMatching

end A401266Lean
