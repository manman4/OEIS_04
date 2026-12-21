import A401266Lean.SwapBlock

/-! Recovering the exchange from its block, and the unique graph edge
between the two block differences. -/

namespace A401266Lean.CubicModel
open Finset
open scoped Classical

variable {S T U Q : Points} {D B : Family} {d w u v : ℕ}

namespace Swap
variable (p : Swap S D B T d w U)
include p

theorem wd : w ≠ d := fun e => not_extension (mem_moves.mp p.move).1 (e.symm ▸ p.ext)

theorem left : d ∉ T := (mem_extensions.mp p.ext).2.1

theorem right : w ∉ T := (mem_sdiff.mp (mem_singles.mp (mem_moves.mp p.move).1).1).2

theorem diff : U \ T = {d,w} := by
  obtain ⟨t,ht,he⟩ := p.form
  rw [he]
  ext a
  simp only [mem_sdiff,mem_insert,mem_singleton]
  have := p.left
  have := p.right
  grind only

theorem recover {d' w' : ℕ} (p' : Swap S D B T d' w' U) : d = d' ∧ w = w' := by
  have eq := p.diff.symm.trans p'.diff
  have hd : d ∈ ({d',w'} : Points) := eq ▸ mem_insert_self _ _
  have hw : w ∈ ({d',w'} : Points) := eq ▸ (by simp : w ∈ ({d,w} : Points))
  simp only [mem_insert,mem_singleton] at hd hw
  have e := hd.resolve_right (fun he => not_extension (mem_moves.mp p'.move).1 (he ▸ p.ext))
  exact ⟨e,hw.resolve_left (fun he => p.wd (he.trans e.symm))⟩

theorem crossing (h : CubicModel S D B) :
    ∃ a ∈ T \ U, ∃ b ∈ U \ T, ({a,b} : Points) ∈ D ∧
      ∀ i ∈ T \ U, ∀ j ∈ U \ T, ({i,j} : Points) ∈ D → i = a ∧ j = b := by
  obtain ⟨u,hu⟩ := card_eq_one.mp (mem_singles.mp (mem_moves.mp p.move).1).2
  obtain ⟨ut,uw⟩ := mem_hits.mp (show u ∈ hits D T w by rw [hu]; simp)
  have ww : w ∈ U \ T := by rw [p.diff]; simp
  have un : u ∉ U := fun hm => free_pair (h.free _ (mem_active.mp p.activeBlock).1)
    hm (mem_sdiff.mp ww).1 uw
  refine ⟨u,mem_sdiff.mpr ⟨ut,un⟩,w,ww,uw,?_⟩
  intro i hi j hj he
  rw [p.diff,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl
  · exact (free_pair (mem_extensions.mp p.ext).2.2
      (mem_insert_of_mem (mem_sdiff.mp hi).1) (mem_insert_self _ _) he).elim
  · have hm := mem_hits.mpr ⟨(mem_sdiff.mp hi).1,he⟩
    rw [hu,mem_singleton] at hm
    exact ⟨hm,rfl⟩

end Swap

noncomputable def result (S : Points) (D B : Family) (T : Points) (d w : ℕ) : Points :=
  if he : ∃ U, Swap S D B T d w U then he.choose else ∅

variable (h : CubicModel S D B)
include h

theorem result_spec (ht : T ∈ B) (hd : d ∈ extensions S D T)
    (hw : w ∈ moves S D T d) : Swap S D B T d w (result S D B T d w) := by
  have he := h.swap_exists ht hd hw
  rw [result,dif_pos he]
  exact he.choose_spec

theorem recover_result {d' w' : ℕ} (ht : T ∈ B) (hd : d ∈ extensions S D T)
    (hw : w ∈ moves S D T d) (hd' : d' ∈ extensions S D T)
    (hw' : w' ∈ moves S D T d')
    (he : result S D B T d w = result S D B T d' w') : d = d' ∧ w = w' := by
  have hp := h.result_spec ht hd hw
  rw [he] at hp
  exact hp.recover (h.result_spec ht hd' hw')

end A401266Lean.CubicModel
