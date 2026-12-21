import A401266Lean.CubicExtensions

/-! Counting the edges leaving an independent four-set. Equality in the
bound on single neighbours forces all remaining outside degrees to be two. -/

namespace A401266Lean.CubicModel
open Finset
open scoped Classical

variable {S T U Q : Points} {D B : Family} {d w u v : ℕ}

def hits (D : Family) (Q : Points) (w : ℕ) :=
  Q.filter fun u => ({u,w} : Points) ∈ D

def singles (S : Points) (D : Family) (Q : Points) :=
  (S \ Q).filter fun w => (hits D Q w).card = 1

theorem mem_hits : u ∈ hits D Q w ↔ u ∈ Q ∧ ({u,w} : Points) ∈ D := mem_filter

theorem mem_singles : w ∈ singles S D Q ↔ w ∈ S \ Q ∧ (hits D Q w).card = 1 :=
  mem_filter

theorem free_pair (hf : Free D Q) (hu : u ∈ Q) (hw : w ∈ Q) :
    ({u,w} : Points) ∉ D := fun he => hf _ he (insert_subset hu (singleton_subset_iff.mpr hw))

variable (h : CubicModel S D B)
include h

theorem hits_sum (hs : Q ⊆ S) (hc : Q.card = 4) (hf : Free D Q) :
    ∑ w ∈ S \ Q, (hits D Q w).card = 12 := by
  have eq (u : ℕ) (hu : u ∈ Q) :
      (S \ Q).filter (fun w => ({u,w} : Points) ∈ D) = Graph.adj D S u := by
    ext w
    rw [mem_filter,mem_sdiff,Graph.mem_adj]
    constructor
    · rintro ⟨⟨hw,hn⟩,he⟩
      exact ⟨⟨fun e => hn (e.symm ▸ hu),hw⟩,he⟩
    · rintro ⟨⟨_,hw⟩,he⟩
      exact ⟨⟨hw,fun hm => free_pair hf hu hm he⟩,he⟩
  unfold hits
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  simp only [← sum_filter,← card_eq_sum_ones]
  have hd : ∀ u ∈ Q, ((S \ Q).filter (fun w => ({u,w} : Points) ∈ D)).card = 3 := by
    intro u hu
    rw [eq u hu,Graph.adj_card h.graph,h.cubic u (hs hu)]
  rw [sum_const_nat hd,hc]

theorem hits_pos (hs : Q ⊆ S) (hc : Q.card = 4) (hf : Free D Q) (hw : w ∈ S \ Q) :
    0 < (hits D Q w).card := by
  obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
  by_contra! hz
  apply h.no_five (insert_subset hw hs) (by rw [card_insert_of_notMem hn,hc])
  apply Graph.extend_free h.graph hw hf
  intro a ha had
  have he := (Graph.mem_adj.mp ((mem_insert.mp had).resolve_left
    (fun e => hn (e.symm ▸ ha)))).2
  exact (not_lt_of_ge hz) (card_pos.mpr ⟨a,mem_hits.mpr ⟨ha,he⟩⟩)

theorem singles_bound (hs : Q ⊆ S) (hc : Q.card = 4) (hf : Free D Q) :
    4 ≤ (singles S D Q).card ∧
      ((singles S D Q).card ≤ 4 → ∀ y ∈ S \ Q, (hits D Q y).card ≤ 2) := by
  let f := fun y => (hits D Q y).card + if (hits D Q y).card = 1 then 1 else 0
  have total : (∑ y ∈ S \ Q, f y) = 12 + (singles S D Q).card := by
    unfold f singles
    rw [sum_add_distrib,h.hits_sum hs hc hf,← sum_filter,← card_eq_sum_ones]
  have le : ∀ y ∈ S \ Q, 2 ≤ f y := by
    intro y hy
    have := h.hits_pos hs hc hf hy
    unfold f
    split <;> omega
  have h16 : (∑ _ ∈ S \ Q, (2 : ℕ)) = 16 := by
    rw [sum_const,card_sdiff_of_subset hs,h.size,hc]; decide
  constructor
  · have := sum_le_sum le
    omega
  · intro bound y hy
    by_contra! gt
    have lt : 2 < f y := by unfold f; omega
    have := sum_lt_sum le ⟨y,hy,lt⟩
    omega

end A401266Lean.CubicModel
