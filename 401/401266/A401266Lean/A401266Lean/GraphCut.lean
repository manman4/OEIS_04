import A401266Lean.GraphBound
import A401266Lean.GraphArithmetic

/-! The neighborhood of a maximum-degree vertex and its complement. -/

namespace A401266Lean.Graph
open Finset

def cross (A B : Points) : Family :=
  (A ×ˢ B).image fun p => ({p.1,p.2} : Points)

theorem cross_flip (A B : Points) : cross A B = cross B A := by
  have sub : ∀ U W, cross U W ⊆ cross W U := by
    intro U W p hp
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,by ext; simp [or_comm]⟩
  exact Finset.Subset.antisymm (sub A B) (sub B A)

variable {G : Family} {V : Points}

theorem cut_bound (hg : G ⊆ V.powersetCard 2) (ht : triangles V G = ∅)
    (hv : V.Nonempty) :
    ∃ A B : Points, A ∪ B = V ∧ Disjoint A B ∧ A.card + B.card = V.card ∧
      G.card ≤ A.card * B.card ∧ (A.card * B.card ≤ G.card → G = cross A B) := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image V (degree G) hv
  let A := adj G V x
  let B := V \ A
  have ha : A ⊆ V := fun _ h => (mem_adj.mp h).1.2
  have hab : A ∪ B = V := union_sdiff_of_subset ha
  have hd : Disjoint A B := disjoint_sdiff_self_right
  have hcard := card_union_of_disjoint hd
  rw [hab] at hcard
  have hit : ∀ p ∈ G, 1 ≤ (p ∩ B).card := by
    intro p hp
    apply card_pos.mpr
    by_contra hn
    apply avoid_adj hg ht hx _ hp
    intro y hy
    by_contra h
    exact hn ⟨y,mem_inter.mpr ⟨hy,mem_sdiff.mpr
      ⟨(mem_powersetCard.mp (hg hp)).1 hy,h⟩⟩⟩
  have upper : ∑ p ∈ G, (p ∩ B).card ≤ A.card * B.card := by
    rw [← degree_sum_on]
    calc
      _ ≤ ∑ _ ∈ B, degree G x := sum_le_sum fun y hy => hmax y (mem_sdiff.mp hy).1
      _ = _ := by simp [A,adj_card hg,Nat.mul_comm]
  refine ⟨A,B,hab,hd,hcard.symm,?_,?_⟩
  · have h := sum_le_sum hit
    simp at h
    exact h.trans upper
  intro he
  have exactHit (p : Points) (hp : p ∈ G) : (p ∩ B).card = 1 := by
    by_contra h
    have hlt : ∑ _ ∈ G, 1 < ∑ t ∈ G, (t ∩ B).card :=
      sum_lt_sum hit ⟨p,hp,lt_of_le_of_ne (hit p hp) (Ne.symm h)⟩
    have hbad := hlt.trans_le (upper.trans he)
    simp at hbad
  refine eq_of_subset_of_card_le ?_ (card_image_le.trans ((card_product A B).le.trans he))
  intro p hp
  obtain ⟨y,z,hn,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (hg hp)).2
  have hv' := (mem_powersetCard.mp (hg hp)).1
  have hy : y ∈ A ∪ B := hab.symm ▸ hv' (mem_insert_self _ _)
  have hz : z ∈ A ∪ B := hab.symm ▸ hv' (by simp : z ∈ ({y,z} : Points))
  rcases mem_union.mp hy with hy|hy <;> rcases mem_union.mp hz with hz|hz
  · exact (avoid_adj hg ht hx _ hp (insert_subset hy (singleton_subset_iff.mpr hz))).elim
  · exact mem_image.mpr ⟨(y,z),mem_product.mpr ⟨hy,hz⟩,rfl⟩
  · exact mem_image.mpr ⟨(z,y),mem_product.mpr ⟨hz,hy⟩,by ext; simp [or_comm]⟩
  · have hc := exactHit _ hp
    rw [inter_eq_left.mpr (insert_subset hy (singleton_subset_iff.mpr hz)),
      (mem_powersetCard.mp (hg hp)).2] at hc
    contradiction

end A401266Lean.Graph
