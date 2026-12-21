import A401266Lean.GraphCut
import A401266Lean.GraphPeel

/-! The quarter bound and its odd-order equality case, under the assumption
that an edge is in at most one triangle. -/

namespace A401266Lean.Graph
open Finset

variable {V W : Points} {G : Family}

theorem restricted (hg : G ⊆ V.powersetCard 2) (hl : System V (triangles V G))
    (hw : W ⊆ V) :
    restrict G W ⊆ W.powersetCard 2 ∧ System W (triangles W (restrict G W)) := by
  have lift : triangles W (restrict G W) ⊆ triangles V G := by
    intro t ht
    obtain ⟨hs,h3,hp⟩ := mem_triangles.mp ht
    exact mem_triangles.mpr ⟨hs.trans hw,h3,fun _ h => (mem_restrict.mp (hp h)).1⟩
  constructor
  · intro p hp
    obtain ⟨hp',hs⟩ := mem_restrict.mp hp
    exact mem_powersetCard.mpr ⟨hs,(mem_powersetCard.mp (hg hp')).2⟩
  · exact ⟨fun _ ht => (mem_triangles.mp ht).1,fun _ ht => hl.triple _ (lift ht),
      fun _ ht _ hu => hl.linear _ (lift ht) _ (lift hu)⟩

theorem quarter_bound (hg : G ⊆ V.powersetCard 2) (hl : System V (triangles V G))
    (hn : 4 ≤ V.card) :
    4*G.card ≤ V.card*V.card ∧
    (7 ≤ V.card → (triangles V G).Nonempty → 4*G.card + 2*V.card ≤ V.card*V.card + 9) := by
  induction hq : V.card using Nat.strong_induction_on generalizing V G with
  | h q ih =>
    by_cases ht : triangles V G = ∅
    · obtain ⟨A,B,_,_,hs,he,_⟩ := cut_bound hg ht (card_pos.mp (by omega))
      have h := quarter A.card B.card
      rw [hs,hq] at h
      exact ⟨by omega,fun _ hx => (hx.ne_empty ht).elim⟩
    obtain ⟨T,hT⟩ := nonempty_iff_ne_empty.mpr ht
    obtain ⟨hs,h3,_⟩ := mem_triangles.mp hT
    let U := V \ T
    have hu : U.card = q - 3 := by
      unfold U
      rw [card_sdiff_of_subset hs,hq,h3]
    have hpeel : G.card ≤ (restrict G U).card + q := hq ▸ peel hg hl hT
    obtain ⟨hg',hl'⟩ := restricted (W := U) hg hl (sdiff_subset : U ⊆ V)
    change restrict G U ⊆ U.powersetCard 2 at hg'
    change System U (triangles U (restrict G U)) at hl'
    by_cases h7 : 7 ≤ q
    · have hi := (ih U.card (by omega) hg' hl' (by omega) rfl).1
      have h := peel_arithmetic (by omega : q = U.card + 3) hpeel hi
      exact ⟨by omega,fun _ _ => h⟩
    · have he := card_le_card hg'
      rw [card_powersetCard,hu] at he
      refine ⟨?_,fun h => (h7 h).elim⟩
      rcases (show q = 4 ∨ q = 5 ∨ q = 6 by omega) with h|h|h
      · rw [h,show (4-3 : ℕ).choose 2 = 0 by decide] at he
        rw [h] at hpeel ⊢
        omega
      · rw [h,show (5-3 : ℕ).choose 2 = 1 by decide] at he
        rw [h] at hpeel ⊢
        omega
      · rw [h,show (6-3 : ℕ).choose 2 = 3 by decide] at he
        rw [h] at hpeel ⊢
        omega

def CompleteBipartite (V : Points) (G : Family) (r : ℕ) : Prop :=
  ∃ A B : Points, A ∪ B = V ∧ Disjoint A B ∧ A.card = r ∧ B.card = r+1 ∧ G = cross A B

theorem odd_extremal {r : ℕ} (hr : 3 ≤ r) (hg : G ⊆ V.powersetCard 2)
    (hl : System V (triangles V G)) (hv : V.card = 2*r+1) (he : r*(r+1) ≤ G.card) :
    G.card = r*(r+1) ∧ CompleteBipartite V G r := by
  obtain ⟨hu,ht⟩ := quarter_bound hg hl (by omega)
  rw [hv,odd_square] at hu ht
  have hempty : triangles V G = ∅ := by
    by_contra hn
    have := ht (by omega) (nonempty_iff_ne_empty.mpr hn)
    omega
  obtain ⟨A,B,hab,hd,hs,hb,hg'⟩ := cut_bound hg hempty (card_pos.mp (by omega))
  refine ⟨by omega,?_⟩
  rcases odd_eq (hs.trans hv) (he.trans hb) with ⟨ha,hb'⟩ | ⟨ha,hb'⟩
  · exact ⟨A,B,hab,hd,ha,hb',hg' (by rw [ha,hb']; exact he)⟩
  · refine ⟨B,A,by rw [union_comm,hab],hd.symm,hb',ha,?_⟩
    rw [cross_flip]
    exact hg' (by rw [ha,hb',Nat.mul_comm]; exact he)

end A401266Lean.Graph
