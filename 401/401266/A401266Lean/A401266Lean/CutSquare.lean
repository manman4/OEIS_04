import A401266Lean.OddBisection

/-! Choose consecutive vertices of the four-cycle. The opposite unused edge stays in the larger side of the balanced link partition. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ}

structure SquareFrame (V : Points) (H : Family) (a b c d : ℕ) : Prop where
  left : a ∈ deficient23 V H
  right : b ∈ deficient23 V H
  edge : ({a,b} : Points) ∈ unused H V
  opposite : ({c,d} : Points) ∈ unused H V
  first : ({a,d} : Points) ∈ unused H V
  second : ({b,c} : Points) ∈ unused H V
  rest : deficient23 V H \ {a,b} = {c,d}

theorem System.square_frame (h : System V H) (hv : V.card = 23) (hc : H.card = 83) :
    ∃ a b c d, SquareFrame V H a b c d := by
  obtain ⟨A,B,ca,cb,dis,eq,l,_,_⟩ := h.square_leave hv hc
  obtain ⟨a,c,ac,rfl⟩ := card_eq_two.mp ca
  obtain ⟨b,d,bd,rfl⟩ := card_eq_two.mp cb
  have left (x : ℕ) (hx : x ∈ ({a,c} : Points)) : x ∈ deficient23 V H :=
    eq ▸ mem_union_left ({b,d} : Points) hx
  have use (x : ℕ) (hx : x ∈ ({a,c} : Points)) (y : ℕ) (hy : y ∈ ({b,d} : Points)) :
      ({x,y} : Points) ∈ unused H V := by
    apply (h.unused_iff (sdiff_subset (left x hx))).mp
    change y ∈ missingPartners V H x
    rwa [l _ hx]
  refine ⟨a,b,c,d,left a (by simp),by rw [← eq]; simp,
    use a (by simp) b (by simp),use c (by simp) d (by simp),
    use a (by simp) d (by simp),by rw [pair_comm]; exact use c (by simp) b (by simp),?_⟩
  have bc : c ≠ b := fun e => disjoint_left.mp dis (by simp : c ∈ ({a,c} : Points)) (by simp [e])
  have ad : d ≠ a := fun e => disjoint_left.mp dis (by simp : a ∈ ({a,c} : Points)) (by simp [e])
  rw [← eq]
  ext z
  simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
  grind

theorem SquareFrame.sub (g : SquareFrame V H a b c d) : ({a,b} : Points) ⊆ V :=
  (mem_powersetCard.mp (mem_filter.mp g.edge).1).1

theorem SquareFrame.ne (g : SquareFrame V H a b c d) : a ≠ b := by
  have he := (mem_powersetCard.mp (mem_filter.mp g.edge).1).2
  rintro rfl
  simp at he

theorem unmatched (hp : ({a,d} : Points) ∈ unused H V) (W : Points) :
    d ∉ (row H W a).biUnion id := by
  intro he
  obtain ⟨p,hp',hm⟩ := mem_biUnion.mp he
  exact (mem_filter.mp hp).2 _ (mem_row.mp hp').2.2
    (insert_subset_insert a (singleton_subset_iff.mpr hm))

end A401266Lean
