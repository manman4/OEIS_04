import A404254Lean.GroupFree

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

variable {V C R T : Vertices}

namespace FarPair
noncomputable def onceSet (G : Graph) (C R : Vertices) :=
  (R \ fullPart G C R).filter fun x => losses G C R x = 1
noncomputable def zeroSet (G : Graph) (C R : Vertices) :=
  (onceSet G C R).filter fun x => (G.nbr C x).card = 0
noncomputable def colored (G : Graph) (C R : Vertices) :=
  onceSet G C R \ zeroSet G C R

variable (h : G.FarPair V C R u v) (n : C.card = 3)
include h n

theorem lossRange (mx : x ∈ R \ fullPart G C R) :
    losses G C R x = 1 ∨ losses G C R x = 2 := by
  obtain ⟨r,e⟩ := mem_sdiff.mp mx
  have d : (G.nbr C x).card ≠ 3 := fun b' => e (mem_filter.mpr ⟨r,b'⟩)
  have l := h.linkSmall r
  have f := h.fewLoss n r
  by_cases eq : (G.nbr C x).card = 2
  · have := (h.pairLoss n r eq).2
    omega
  · have := (h.lightLoss n r (by omega)).2
    omega

theorem onceInfo (mx : x ∈ onceSet G C R) :
    x ∈ singles G R u v ∧ ((G.nbr C x).card = 0 ∨
      ((G.nbr C x).card = 2 ∧ (remPart G C R x).card = 6)) := by
  obtain ⟨m,k'⟩ := mem_filter.mp mx
  obtain ⟨r,e⟩ := mem_sdiff.mp m
  have d : (G.nbr C x).card ≠ 3 := fun b' => e (mem_filter.mpr ⟨r,b'⟩)
  have l := h.linkSmall r
  have s' : both G u v x = 0 → x ∈ singles G R u v := fun z' =>
    mem_filter.mpr ⟨r,fun p' => by simp [both,p'] at z'⟩
  by_cases eq : (G.nbr C x).card = 2
  · obtain ⟨a',b'⟩ := h.pairLoss n r eq
    have := h.missFloor n r
    have := remCount G C R x
    exact ⟨s' (by omega),.inr ⟨eq,by omega⟩⟩
  · have := (h.lightLoss n r (by omega)).2
    exact ⟨s' (by omega),.inl (by omega)⟩

theorem costLimit : (onceSet G C R).card + 2 * (zeroSet G C R).card ≤ 12 := by
  let g := fun l => 3 - (G.nbr C l).card
  have sub : onceSet G C R ⊆ singles G R u v := fun _ m => (h.onceInfo n m).1
  have le : (∑ i ∈ onceSet G C R, g i) ≤ 12 :=
    by
      have a' := sum_sdiff sub (f := g)
      have b' : (∑ i ∈ singles G R u v, g i) ≤ 12 := h.singleCost n
      omega
  have eq : (∑ i ∈ onceSet G C R, g i) =
      ∑ i ∈ onceSet G C R, (1 + (if (G.nbr C i).card = 0 then 2 else 0)) := by
    apply sum_congr rfl
    intro l ml
    rcases (h.onceInfo n ml).2 with e|⟨e,_⟩ <;> simp [g,e]
  rw [eq,sum_add_distrib,← sum_filter] at le
  simpa [zeroSet,mul_comm] using le

theorem coloredInfo (m : x ∈ colored G C R) :
    x ∈ R ∧ losses G C R x = 1 ∧ (G.nbr C x).card = 2 ∧ (remPart G C R x).card = 6 := by
  obtain ⟨s',o⟩ := mem_sdiff.mp m
  obtain ⟨r,d⟩ := mem_filter.mp s'
  exact ⟨(mem_sdiff.mp r).1,d,(h.onceInfo n s').2.resolve_left
    (fun e => o (mem_filter.mpr ⟨s',e⟩))⟩

end FarPair

end A404254Lean.Graph
