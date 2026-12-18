import Mathlib.Algebra.BigOperators.Ring.Finset
import A403799Lean.LowerBounds

/-! Count repeated pairs on 4-sets. Affine minorants also certify the
dynamic-programming cutoffs without trusting its numerical minima. -/
namespace A403799
open Finset
variable {n k : ℕ} (c : Coloring n k)

def fibre (i : Fin k) := (edges univ).filter fun e => c e = i
def pairs (i : Fin k) := (fibre c i).powersetCard 2
def adjacent (i : Fin k) := (pairs c i).filter fun p => (support p).card = 3
def quads (p : PairSet n) := ((univ : Finset (Fin n)).powersetCard 4).filter
  fun s => support p ⊆ s
def cost (n e b : ℕ) := e.choose 2 + (n-4)*b

lemma pair_data {i : Fin k} {p} (hp : p ∈ pairs c i) :
    Repeat c univ p ∧ ((support p).card = 3 ∨ (support p).card = 4) ∧
      ∀ e ∈ p, c e = i := by
  obtain ⟨hs,h2⟩ := mem_powersetCard.mp hp
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h2
  obtain ⟨ha,ea⟩ := mem_filter.mp (hs (by simp : a ∈ ({a,b} : PairSet n)))
  obtain ⟨hb,eb⟩ := mem_filter.mp (hs (by simp : b ∈ ({a,b} : PairSet n)))
  refine ⟨⟨a,ha,b,hb,hab,ea.trans eb.symm,rfl⟩,?_,fun e he => (mem_filter.mp (hs he)).2⟩
  rw [support_pair]
  have h1 := (mem_powersetCard.mp ha).2
  have h2 := (mem_powersetCard.mp hb).2
  have h3 := card_union_le a b
  have h4 : a ⊂ a ∪ b := by
    refine ⟨subset_union_left, fun h => hab.symm ?_⟩
    exact eq_of_subset_of_card_le (subset_union_right.trans h) (by omega)
  have := card_lt_card h4
  omega

lemma cost_eq (hn : 4 ≤ n) (i : Fin k) :
    cost n (fibre c i).card (adjacent c i).card =
      ∑ p ∈ pairs c i, (quads p).card := by
  calc
    _ = ∑ p ∈ pairs c i, (1 + if (support p).card = 3 then n-4 else 0) := by
      rw [sum_add_distrib,← sum_filter]
      simp [cost,adjacent,pairs,card_powersetCard,mul_comm]
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      have h := (pair_data c hp).2.1
      rw [quads,extension_count _ (by omega)]
      rcases h with h|h <;> simp [h]; omega

lemma double_count (hn : 4 ≤ n) (hc : Valid c) :
    ∑ i, cost n (fibre c i).card (adjacent c i).card ≤ n.choose 4 := by
  let U := fun i => (pairs c i).biUnion quads
  have uniq : ∀ i j : Fin k, ∀ p ∈ pairs c i, ∀ q ∈ pairs c j,
      ∀ s ∈ quads p, s ∈ quads q → p = q ∧ i = j := by
    intro i j p hp q hq s hs ht
    have h := (mem_powersetCard.mp (mem_filter.mp hs).1).2
    have e := unique_on_small hn hc h.le
      ((pair_data c hp).1.restrict.mono (mem_filter.mp hs).2)
      ((pair_data c hq).1.restrict.mono (mem_filter.mp ht).2)
    subst q
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < p.card by rw [(mem_powersetCard.mp hp).2]; decide)
    exact ⟨rfl,((pair_data c hp).2.2 x hx).symm.trans ((pair_data c hq).2.2 x hx)⟩
  have hU : ∀ i, (U i).card = cost n (fibre c i).card (adjacent c i).card := by
    intro i
    unfold U; rw [cost_eq c hn,card_biUnion]
    intro p hp q hq ne
    exact disjoint_left.mpr fun s hs ht => ne (uniq i i p hp q hq s hs ht).1
  have sub : univ.biUnion U ⊆ (univ : Finset (Fin n)).powersetCard 4 := by
    intro s hs
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hs
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hp).1
  have h := card_le_card sub
  rw [card_powersetCard,card_univ,Fintype.card_fin,card_biUnion] at h
  · simpa only [hU] using h
  · intro i _ j _ ne
    apply disjoint_left.mpr
    intro s hi hj
    obtain ⟨p,hp,hs⟩ := mem_biUnion.mp hi
    obtain ⟨q,hq,ht⟩ := mem_biUnion.mp hj
    exact ne (uniq i j p hp q hq s hs ht).2

/-- For each newly inserted edge, each already present endpoint gives
a different adjacent pair. -/
lemma endpoint_bound (s : PairSet n) (hs : ∀ e ∈ s, e.card = 2) :
    2*s.card ≤ (support s).card +
      ((s.powersetCard 2).filter fun p => (support p).card = 3).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    have he2 := hs e (by simp)
    have hs' : ∀ f ∈ s, f.card = 2 := fun f h => hs f (mem_insert_of_mem h)
    specialize ih hs'
    let U := e ∩ support s
    have get : ∀ x ∈ U, ∃ f ∈ s, x ∈ f := by
      intro x hx
      exact mem_biUnion.mp (mem_inter.mp hx).2
    choose! F hF hmem using get
    have hunique : ∀ x ∈ U, e ∩ F x = {x} := by
      intro x hx
      have sub : ({x} : Finset _) ⊆ e ∩ F x :=
        singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hx).1,hmem x hx⟩)
      apply (eq_of_subset_of_card_le sub ?_).symm
      rw [card_singleton]
      have lt : e ∩ F x ⊂ e := by
        refine ⟨inter_subset_left,fun h => he ?_⟩
        have eq := eq_of_subset_of_card_le (h.trans inter_subset_right)
          (show (F x).card ≤ e.card by rw [hs' _ (hF x hx),he2])
        exact eq.symm ▸ hF x hx
      have := card_lt_card lt
      omega
    let V := U.image fun x => ({e,F x} : PairSet n)
    have hv : V.card = U.card := by
      apply card_image_iff.mpr
      intro x hx y hy h
      change ({e,F x} : PairSet n) = {e,F y} at h
      have hm : F x ∈ ({e,F y} : PairSet n) := by rw [← h]; simp
      have ne : F x ≠ e := fun eq => he (eq ▸ hF x hx)
      have eq : F x = F y := by simpa [ne] using hm
      have a := hunique x hx
      rw [eq,hunique y hy] at a
      simpa using a.symm
    let A := fun t : PairSet n => (t.powersetCard 2).filter fun p => (support p).card = 3
    have sub : A s ∪ V ⊆ A (insert e s) := by
      intro p hp
      rcases mem_union.mp hp with ha | ha
      · obtain ⟨h1,h2⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨powersetCard_mono (subset_insert _ _) h1,h2⟩
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        have h := hF x hx
        have ne : e ≠ F x := fun eq => he (eq.symm ▸ h)
        have eq := card_union_add_card_inter e (F x)
        rw [hunique x hx,card_singleton,he2,hs' _ h] at eq
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,by simp [ne]⟩,?_⟩
        · intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp [h]
        · rw [support_pair]; omega
    have hd : Disjoint (A s) V := by
      apply disjoint_left.mpr
      intro p hp hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      exact he ((mem_powersetCard.mp (mem_filter.mp hp).1).1 (by simp))
    have h := card_le_card sub
    rw [card_union_of_disjoint hd,hv] at h
    have eq := card_union_add_card_inter e (support s)
    have hi : support (insert e s) = e ∪ support s := by simp [support]
    rw [card_insert_of_notMem he,hi]
    change 2*s.card ≤ (support s).card + (A s).card at ih
    change _ ≤ _ + (A (insert e s)).card
    unfold U at h
    omega


lemma fibre_total : ∑ i, (fibre c i).card = n.choose 2 := by
  have h := card_eq_sum_card_fiberwise (s := edges (univ : Finset (Fin n)))
    (t := univ) (f := c) (fun x _ => mem_univ (c x))
  simpa [fibre,edges,card_powersetCard] using h.symm

theorem affine_bound (hn : 4 ≤ n) (hc : Valid c) (L R : ℕ)
    (minor : ∀ e b : ℕ, 2*e ≤ n+b → L*e ≤ cost n e b + R) :
    L*n.choose 2 ≤ n.choose 4 + k*R := by
  have h : ∀ i, 2*(fibre c i).card ≤ n+(adjacent c i).card := by
    intro i
    have a := endpoint_bound (fibre c i)
      (fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2)
    have b := card_le_univ (support (fibre c i))
    rw [Fintype.card_fin] at b
    exact a.trans (Nat.add_le_add_right b _)
  have bound := sum_le_sum (s := univ) (fun i _ => minor _ _ (h i))
  rw [← mul_sum,fibre_total,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at bound
  exact bound.trans (Nat.add_le_add_right (double_count c hn hc) _)

theorem small_exclusions : ¬ Feasible 6 4 ∧ ¬ Feasible 7 6 ∧ ¬ Feasible 8 6 := by
  refine ⟨fun h => (by decide : ¬ 5 ≤ 4) (four_bound (by decide) h),?_,?_⟩
  · rintro ⟨f,hf⟩
    apply (by decide : ¬ 6*Nat.choose 7 2 ≤ Nat.choose 7 4 + 6*15)
    apply affine_bound f (by decide) hf
    intro e b hb
    unfold cost
    rw [Nat.choose_two_right]
    by_cases h : e ≤ 3
    · interval_cases e <;> norm_num; omega
    · have : 12 ≤ e*(e-1) := Nat.mul_le_mul (by omega : 4 ≤ e) (by omega : 3 ≤ e-1)
      omega
  · rintro ⟨f,hf⟩
    apply (by decide : ¬ 12*Nat.choose 8 2 ≤ Nat.choose 8 4 + 6*42)
    apply affine_bound f (by decide) hf
    intro e b hb
    unfold cost
    rw [Nat.choose_two_right]
    by_cases h : e ≤ 4
    · interval_cases e <;> norm_num; omega
    · have low : 5 ≤ e := by omega
      have h' : 8*e ≤ e*(e-1)+20 := by
        have eq : e = (e-5)+5 := by omega
        have eq' : e-1 = (e-5)+4 := by omega
        nlinarith [Nat.zero_le ((e-5)*(e-5)),congrArg (fun x => x*(e-1)) eq,
          congrArg (fun x => (e-5+5)*x) eq']
      omega

/-- A DP table giving lower bounds for every transition is sound even
when several component profiles have the same edge count. -/
theorem dp_bound (N : ℕ) (D : ℕ → ℕ → ℕ) (init : D 0 0 = 0)
    (step : ∀ i s e b, i < k → s+e ≤ N.choose 2 → 2*b ≤ e → 2*e ≤ N+b →
      D (i+1) (s+e) ≤ D i s + cost N e b)
    (S : Finset (Fin k)) (E B : Fin k → ℕ) (h : ∀ i ∈ S, 2*B i ≤ E i ∧ 2*E i ≤ N+B i)
    (tot : ∑ i ∈ S, E i ≤ N.choose 2) :
    D S.card (∑ i ∈ S, E i) ≤ ∑ i ∈ S, cost N (E i) (B i) := by
  induction S using Finset.induction_on with
  | empty => simp [init]
  | @insert i S hi ih =>
    have sz := card_le_univ (insert i S)
    rw [card_insert_of_notMem hi,Fintype.card_fin] at sz
    rw [sum_insert hi,add_comm (E i)] at tot
    rw [card_insert_of_notMem hi,sum_insert hi,sum_insert hi,add_comm (E i),add_comm (cost ..)]
    obtain ⟨p,q⟩ := h i (mem_insert_self ..)
    exact (step _ _ _ _ (by omega) tot p q).trans
      (Nat.add_le_add_right (ih (fun j hj => h j (mem_insert_of_mem hj)) (by omega)) _)

/-- Distinct cherries of the same colour share no edge. Consequently
the C++ loops with b paths and e-2b singleton edges include every colour. -/
lemma dp_profile (hn : 4 ≤ n) (hc : Valid c) (i : Fin k) :
    2*(adjacent c i).card ≤ (fibre c i).card ∧
    2*(fibre c i).card ≤ n+(adjacent c i).card := by
  constructor
  · have sub : (adjacent c i).biUnion id ⊆ fibre c i := by
      intro e he
      obtain ⟨p,hp,a⟩ := mem_biUnion.mp he
      exact (mem_powersetCard.mp (mem_filter.mp hp).1).1 a
    have s := card_le_card sub
    have dis : Set.PairwiseDisjoint (↑(adjacent c i) : Set (PairSet n)) id := by
      intro p hp q hq ne
      apply disjoint_left.mpr
      intro e he he'
      change p ∈ adjacent c i at hp
      change q ∈ adjacent c i at hq
      change e ∈ p at he
      change e ∈ q at he'
      have a := mem_filter.mp hp
      have b := mem_filter.mp hq
      have bound := triangles_linear hn hc (p := p) (q := q)
        ⟨(pair_data c a.1).1,a.2⟩ ⟨(pair_data c b.1).1,b.2⟩ ne
      have sz := (mem_powersetCard.mp (mem_filter.mp
        ((mem_powersetCard.mp a.1).1 he)).1).2
      have sube : e ⊆ support p ∩ support q := fun x hx => mem_inter.mpr
        ⟨mem_biUnion.mpr ⟨e,he,hx⟩,mem_biUnion.mpr ⟨e,he',hx⟩⟩
      have := card_le_card sube
      omega
    rw [card_biUnion dis] at s
    have eq : ∀ p ∈ adjacent c i, (id p).card = 2 :=
      fun _ hp => (mem_powersetCard.mp (mem_filter.mp hp).1).2
    rw [sum_congr rfl eq] at s
    simpa [mul_comm] using s
  · have h := endpoint_bound (fibre c i)
      (fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2)
    exact h.trans (Nat.add_le_add_right (by simpa using card_le_univ (support (fibre c i))) _)

theorem dp_exclusion (hn : 4 ≤ n) (D : ℕ → ℕ → ℕ) (init : D 0 0 = 0)
    (step : ∀ i s e b, i < k → s+e ≤ n.choose 2 → 2*b ≤ e → 2*e ≤ n+b →
      D (i+1) (s+e) ≤ D i s + cost n e b)
    (cut : n.choose 4 < D k (n.choose 2)) : ¬ Feasible n k := by
  rintro ⟨f,hf⟩
  have h := dp_bound n D init step univ (fun i => (fibre f i).card)
    (fun i => (adjacent f i).card) (fun i _ => dp_profile f hn hf i) (fibre_total f).le
  rw [card_univ,Fintype.card_fin,fibre_total] at h
  exact (not_lt.mpr (h.trans (double_count f hn hf))) cut

end A403799
