import A404254Lean.Term25.Fourteen
import A404254Lean.Supply

/-! Counting the cross edges, including all rows left after either prefix. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s H M A B : Vertices} {v x z k C : ℕ}

noncomputable def weight (G : Graph) (M A : Vertices) :=
  ∑ i ∈ A, (G.nbr M i).card

theorem total (d : Band G s) (m : v ∈ s) :
    weight G (G.miss s v) (G.nbr s v) ≤ G.supply (G.miss s v) (G.miss s v) 13 := by
  rw [weight,cross_sum]
  apply sum_compare
  intro i p
  exact Nat.le_sub_of_add_le (column d m p).2

theorem last_total (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25) (d : Band G s)
    (f : Unavoidable G s) (m : v ∈ lowSet G s) :
    let H := G.nbr s v
    let M := G.miss s v
    60 ≤ weight G M H ∧ weight G M H ≤ G.supply M M 13 ∧
    ∀ z ∈ M, 13 - (G.nbr M z).card = 2 + (G.compl.nbr M z).card ∧
      13 - (G.nbr M z).card ≤ 8 ∧
      13 - (G.nbr M z).card - 1 ≤ (G.nbr H z).card ∧
      (G.nbr H z).card ≤ 13 - (G.nbr M z).card := by
  obtain ⟨u,c⟩ := mem_filter.mp m
  have p := G.card_nbr_add_miss u
  have cm : (G.miss s v).card = 12 := by omega
  refine ⟨?_,total d u,?_⟩
  · have h := cost_floor (G:=G) (H:=G.miss s v) (u:=G.nbr s v)
      (fun i hi => (row_weight b d n f m hi).2.2.1)
    rw [c] at h
    exact h
  intro z l
  have g := column d u l
  have j := (b.family a n u).2 (fun i mi => (d i mi).1) z l
  have := G.card_nbr_add_miss l
  rw [comp_miss] at j ⊢
  omega

theorem prefix_cost (p : A ⊆ H) (h : weight G M H ≤ C)
    (lo : ∀ i ∈ H \ A, k ≤ (G.nbr M i).card) :
    weight G M A + (H.card - A.card) * k ≤ C ∧
    ∀ y ∈ H \ A, weight G M A + (H.card - A.card - 1) * k + (G.nbr M y).card ≤ C := by
  have j : weight G M (H \ A) + weight G M A = weight G M H :=
    sum_sdiff p
  have l := cost_floor lo
  rw [card_sdiff_of_subset p,mul_comm] at l
  change _ ≤ weight G M (H \ A) at l
  refine ⟨by omega,?_⟩
  intro y my
  have b := cost_floor (G:=G) (H:=M) (u:=(H \ A).erase y)
    (fun i mi => lo i (mem_erase.mp mi).2)
  rw [card_erase_of_mem my,card_sdiff_of_subset p,mul_comm] at b
  have e := Nat.add_le_add_right b (G.nbr M y).card
  rw [sum_erase_add _ _ my] at e
  change _ ≤ weight G M (H \ A) at e
  omega

theorem six_cost (b : Bad G s) (d : Band G s) (m : v ∈ lowSet G s)
    (p : A ⊆ G.nbr s v) (c : A.card = 6) :
    weight G (G.miss s v) A + 24 ≤ G.supply (G.miss s v) (G.miss s v) 13 := by
  obtain ⟨u,n⟩ := mem_filter.mp m
  have j := (prefix_cost p (total d u) (fun i mi => (row b d u (mem_sdiff.mp mi).1).1)).1
  rw [n,c] at j
  exact j

theorem cheapest (h : Inside G H) (c : H.card = 12) (M : Vertices) :
    ∃ x ∈ H, ∃ A ⊆ H, ∃ B ⊆ H, A.card = 3 ∧ B.card = 3 ∧ G.indep A ∧ G.indep B ∧
      Disjoint A B ∧ x ∈ A ∧ ∀ i ∈ H, (G.nbr M x).card ≤ (G.nbr M i).card := by
  obtain ⟨x,m,l⟩ := exists_min_image H (fun i => (G.nbr M i).card) (card_pos.mp (by omega))
  obtain ⟨A,p,u,a,r⟩ := member_three h.free h.hit c m
  obtain ⟨B,q,v,b,d⟩ := second_three h.free c p u
  exact ⟨x,m,A,p,B,q,u,v,a,b,d.symm,r,l⟩

theorem two_triples (p : A ⊆ H) (q : B ⊆ H) (j : Disjoint A B) (u : A.card = 3)
    (v : B.card = 3) (n : H.card = 12) (h : weight G M H ≤ C)
    (lo : ∀ i ∈ H, k ≤ (G.nbr M i).card) :
    weight G M A + weight G M B + 6*k ≤ C ∧
    ∀ y ∈ H \ (A ∪ B), weight G M A + weight G M B + 5*k + (G.nbr M y).card ≤ C := by
  have l := prefix_cost (union_subset p q) h (fun i mi => lo i (mem_sdiff.mp mi).1)
  have e : weight G M (A ∪ B) = weight G M A + weight G M B := sum_union j
  rw [e,card_union_of_disjoint j,n,u,v] at l
  exact l

theorem triple_min (p : A ⊆ H) (q : B ⊆ H) (j : Disjoint A B) (u : A.card = 3)
    (v : B.card = 3) (n : H.card = 12) (h : weight G M H ≤ C)
    (lo : ∀ i ∈ H, k ≤ (G.nbr M i).card) (hi : ∀ i ∈ H, (G.nbr M i).card ≤ 9)
    {t : ℕ} (mt : t ≤ weight G M B) : weight G M A + t + 6*k ≤ C ∧ weight G M B < 100 := by
  have l := (two_triples p q j u v n h lo).1
  have b := sum_bound (s:=B) (fun i => (G.nbr M i).card) 9 (fun i mi => hi i (q mi))
  change weight G M B ≤ B.card * 9 at b
  omega

theorem nine_more (p : A ⊆ H) (u : A.card = 3) (n : H.card = 12) (h : weight G M H ≤ C)
    (lo : ∀ i ∈ H, k ≤ (G.nbr M i).card) (cap : (G.nbr H z).card ≤ 8) :
    (∀ y ∈ H \ A, k ≤ (G.nbr M y).card ∧
      weight G M A + (G.nbr M y).card + 8*k ≤ C) ∧
    ¬(∀ y ∈ H \ A, G.adj y z) := by
  constructor
  · intro y m
    have l := (prefix_cost p h (fun i mi => lo i (mem_sdiff.mp mi).1)).2 y m
    rw [n,u] at l
    exact ⟨lo y (mem_sdiff.mp m).1,by omega⟩
  intro e
  have r : H \ A ⊆ G.nbr H z := fun i m =>
    mem_filter.mpr ⟨(mem_sdiff.mp m).1,G.symm (e i m)⟩
  have l := (card_le_card r).trans cap
  rw [card_sdiff_of_subset p,n,u] at l
  omega

theorem stop_rule (p : A ⊆ H) (n : H.card = 12) (h : weight G M H ≤ C)
    (lo : ∀ i ∈ H \ A, k ≤ (G.nbr M i).card) :
    (∀ t ≤ k, weight G M A + (12 - A.card)*t ≤ C) ∧
    ∀ y ∈ H \ A, ∀ t ≤ (G.nbr M y).card, weight G M A + (11 - A.card)*k + t ≤ C := by
  obtain ⟨j,l⟩ := prefix_cost p h lo
  rw [n] at j l
  refine ⟨fun t e => (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _).trans j,?_⟩
  intro y m t e
  rw [show 11 - A.card = 12 - A.card - 1 by omega]
  exact (Nat.add_le_add_left e _).trans (l y m)

end A404254Lean.Term25
