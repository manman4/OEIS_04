import A401266Lean.BalancedPairs

/-! Balanced independent sides for the links of an unused pair. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {A B W : Points} {M R : Family}

theorem PairsOn.free_side (g : PairsOn W M) (sub : M ⊆ R) (h : avoids (paired R) A) :
    Free M A := by
  intro p hp hs
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp (g.size _ hp)
  exact h a (hs (by simp)) b (hs (by simp)) ⟨ab,sub hp⟩

theorem PairsOn.bisect (g : PairsOn W M) (k : PairsOn W R) (he : W.card % 2 = 0) :
    ∃ A B : Points, A ∪ B = W ∧ Disjoint A B ∧ A.card = B.card ∧
      Free M A ∧ Free M B ∧ Free R A ∧ Free R B := by
  obtain ⟨L,sub,j,eq⟩ := g.complete he
  obtain ⟨A,B,e,d,c,a,b,r,s⟩ := j.rule.balanced (fun _ hz => j.partner eq hz) k.rule
  exact ⟨A,B,e,d,c,g.free_side sub a,g.free_side sub b,k.free_side Subset.rfl r,
    k.free_side Subset.rfl s⟩

namespace System
variable (h : System V H)
include h

theorem row_pairs (hx : x ∉ W) : PairsOn W (row H W x) :=
  ⟨fun _ hp => (mem_row.mp hp).1,fun _ hp => (mem_row.mp hp).2.1,h.row_matching hx⟩

theorem unused_extend (hu : ({x,y} : Points) ∈ unused H V) (hs : T ⊆ W)
    (ht : Free H T) (ha : Free (row H W x) T) (hb : Free (row H W y) T) :
    Free H (insert x (insert y T)) := by
  apply (h.free_insert (insert_subset_insert y hs)).mpr
  refine ⟨(h.free_insert hs).mpr ⟨ht,hb⟩,?_⟩
  intro p hp ht'
  have ny : y ∉ p := fun hm =>
    (mem_filter.mp hu).2 _ (mem_row.mp hp).2.2 (insert_subset_insert x (singleton_subset_iff.mpr hm))
  have sub : p ⊆ T := fun z hz => (mem_insert.mp (ht' hz)).resolve_left (fun e => ny (e ▸ hz))
  exact ha p (mem_row.mpr ⟨sub.trans hs,(mem_row.mp hp).2⟩) sub

theorem side_alpha (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y)
    (hu : ({x,y} : Points) ∈ unused H V) (ha : A ⊆ W) (hw : W ⊆ V)
    (nx : x ∉ W) (ny : y ∉ W) (fx : Free (row H W x) A) (fy : Free (row H W y) A) :
    alpha A (restrict H A) + 2 ≤ alpha V H := by
  obtain ⟨T,ht,hf,c⟩ := alpha_attained (h.restrictTo A)
  have tw := ht.trans ha
  have fr := h.unused_extend hu tw ((free_restrict ht).mp hf) (fx.subset ht) (fy.subset ht)
  have le := le_alpha (insert_subset hx (insert_subset hy (tw.trans hw))) fr
  rw [card_insert_of_notMem (fun hz => nx (tw ((mem_insert.mp hz).resolve_left ne))),
    card_insert_of_notMem (fun hz => ny (tw hz)),c] at le
  exact le

theorem nine_sides (hv : V.card = 20) (ha : alpha V H ≤ 7)
    (hx : x ∈ V) (hy : y ∈ V.erase x \ neighbors H V x) :
    ∃ A B : Points, A ∪ B = (V.erase x).erase y ∧ Disjoint A B ∧ A.card = 9 ∧ B.card = 9 ∧
      alpha A (restrict H A) ≤ 5 ∧ alpha B (restrict H B) ≤ 5 := by
  let W := (V.erase x).erase y
  have hy' := (mem_sdiff.mp hy).1
  have hc : W.card = 18 := by unfold W; rw [card_erase_of_mem hy',card_erase_of_mem hx,hv]
  have nx : x ∉ W := fun hm => notMem_erase _ _ (mem_erase.mp hm).2
  have ny : y ∉ W := notMem_erase _ _
  have hw : W ⊆ V := (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨A,B,e,d,c,ax,bx,ay',by'⟩ := (h.row_pairs nx).bisect (h.row_pairs ny) (by omega)
  have sum := card_union_of_disjoint d
  rw [e,hc] at sum
  have hpair := (h.unused_iff hx).mp hy
  obtain ⟨ne,yv⟩ := mem_erase.mp hy'
  have aa := h.side_alpha hx yv ne.symm hpair (show A ⊆ W by rw [← e]; exact subset_union_left)
    hw nx ny ax ay'
  have ab := h.side_alpha hx yv ne.symm hpair (show B ⊆ W by rw [← e]; exact subset_union_right)
    hw nx ny bx by'
  exact ⟨A,B,e,d,by omega,by omega,by omega,by omega⟩

end System

end A401266Lean
