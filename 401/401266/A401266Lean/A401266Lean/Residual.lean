import A401266Lean.OddGraph

/-! On a set of possible one-point extensions of Q, discard precisely the
pairs that complete a block with a point of Q. -/

namespace A401266Lean
open Finset

def residual (H : Family) (Q W : Points) : Family :=
  W.powersetCard 2 \ Q.biUnion (row H W)

variable {V Q W T : Points} {H : Family} {r : ℕ}

theorem System.residual_count (h : System V H) (hd : Disjoint Q W)
    (hq : Q.card = r) (hw : W.card = 2*r+1) :
    r*(r+1) ≤ (residual H Q W).card := by
  have hcut : (Q.biUnion (row H W)).card ≤ r*r := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ Q, r := by
        apply sum_le_sum
        intro x hx
        have := h.row_size (S := W) (disjoint_left.mp hd hx)
        omega
      _ = _ := by simp [hq]
  have hs : Q.biUnion (row H W) ⊆ W.powersetCard 2 := by
    intro p hp
    obtain ⟨_,_,hh⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hh).1
  unfold residual
  rw [card_sdiff_of_subset hs,card_powersetCard,hw,Nat.choose_two_right,
    Nat.add_sub_cancel,Nat.mul_comm (2*r+1),Nat.mul_assoc]
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm r 2]
  omega

theorem System.residual_triangle (h : System V H) (hq : Q ⊆ V) (hw : W ⊆ V)
    (hd : Disjoint Q W) (hf : Free H Q) (ha : alpha V H ≤ Q.card + 2)
    (hext : ∀ x ∈ W, Free H (insert x Q))
    (ht : T ∈ triangles W (residual H Q W)) : T ∈ H := by
  obtain ⟨hs,h3,hpairs⟩ := mem_triangles.mp ht
  have hn : ¬ Free H (Q ∪ T) := by
    intro hfree
    have hc := (le_alpha (union_subset hq (hs.trans hw)) hfree).trans ha
    rw [card_union_of_disjoint (hd.mono_right hs),h3] at hc
    omega
  unfold Free at hn
  push Not at hn
  obtain ⟨e,he,hes⟩ := hn
  have hc := h.triple e he
  have hp : e \ Q ⊆ T := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (hes h1)).resolve_left h2
  have heq : e = e \ Q ∪ e ∩ Q := by ext; simp; tauto
  have hsum : (e \ Q).card + (e ∩ Q).card = 3 := by
    rw [← card_union_of_disjoint (show Disjoint (e \ Q) (e ∩ Q) from
      disjoint_sdiff_self_left.mono_right inter_subset_right),← heq,hc]
  rcases (show (e \ Q).card = 0 ∨ (e \ Q).card = 1 ∨
      (e \ Q).card = 2 ∨ (e \ Q).card = 3 by omega) with h0|h1|h2|h3'
  · have hz := card_eq_zero.mp h0
    rw [hz,empty_union] at heq
    exact (hf _ he (heq.symm ▸ (inter_subset_right : e ∩ Q ⊆ Q))).elim
  · obtain ⟨x,hx⟩ := card_eq_one.mp h1
    have hxt := hs (hp (by rw [hx]; simp : x ∈ e \ Q))
    apply (hext x hxt e he ?_).elim
    calc
      e = _ := heq
      _ ⊆ insert x Q := by rw [hx,singleton_union]; exact insert_subset_insert _ inter_subset_right
  · obtain ⟨x,hx⟩ := card_eq_one.mp (show (e ∩ Q).card = 1 by omega)
    have hxq := (mem_inter.mp (by rw [hx]; simp : x ∈ e ∩ Q)).2
    have hb := mem_sdiff.mp (hpairs (mem_powersetCard.mpr ⟨hp,h2⟩))
    have hi : insert x (e \ Q) = e := by
      rw [hx,union_comm,singleton_union] at heq
      exact heq.symm
    exact (hb.2 (mem_biUnion.mpr ⟨x,hxq,mem_row.mpr
      ⟨hp.trans hs,h2,by rwa [hi]⟩⟩)).elim
  · have ht' := eq_of_subset_of_card_le hp (by omega)
    have hzero := card_eq_zero.mp (show (e ∩ Q).card = 0 by omega)
    rw [ht',hzero,union_empty] at heq
    exact heq ▸ he

theorem System.residual_bipartite (h : System V H) (hq : Q ⊆ V) (hw : W ⊆ V)
    (hd : Disjoint Q W) (hf : Free H Q) (ha : alpha V H ≤ Q.card + 2)
    (hext : ∀ x ∈ W, Free H (insert x Q)) (hr : 3 ≤ r)
    (hc : Q.card = r) (hn : W.card = 2*r+1) :
    (residual H Q W).card = r*(r+1) ∧ Graph.CompleteBipartite W (residual H Q W) r := by
  have hsub : triangles W (residual H Q W) ⊆ H :=
    fun _ ht => h.residual_triangle hq hw hd hf ha hext ht
  exact Graph.odd_extremal hr (sdiff_subset : residual H Q W ⊆ W.powersetCard 2)
    ⟨fun _ ht => (mem_triangles.mp ht).1,fun _ ht => h.triple _ (hsub ht),
      fun _ ht _ hu => h.linear _ (hsub ht) _ (hsub hu)⟩ hn (h.residual_count hd hc hn)

end A401266Lean
