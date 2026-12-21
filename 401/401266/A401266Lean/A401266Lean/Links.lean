import A401266Lean.Definitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Links in a linear triple system. An outside point determines a matching
on the inside set. Its edges meet every independent set of maximum allowed size. -/

namespace A401266Lean
open Finset

variable {V S T : Points} {H : Family} {x y : ℕ}

def row (H : Family) (S : Points) (x : ℕ) : Family :=
  (S.powersetCard 2).filter fun p => insert x p ∈ H

@[simp] theorem mem_row {p : Points} :
    p ∈ row H S x ↔ p ⊆ S ∧ p.card = 2 ∧ insert x p ∈ H := by
  simp [row, mem_powersetCard, and_assoc]

theorem System.row_matching (h : System V H) (hx : x ∉ S) :
    (row H S x : Set Points).PairwiseDisjoint id := by
  intro p hp q hq hpq
  obtain ⟨hps,_,hpt⟩ := mem_row.mp hp
  obtain ⟨hqs,_,hqt⟩ := mem_row.mp hq
  refine disjoint_left.mpr ?_
  intro z hz hw
  change z ∈ p at hz
  change z ∈ q at hw
  have hxz : x ≠ z := by rintro rfl; exact hx (hps hz)
  have he := linear_iff_unique_pair.mp h.linear {x,z}
    (card_eq_two.mpr ⟨x,z,hxz,rfl⟩) _ hpt _ hqt
    (by simp [hz]) (by simp [hw])
  have hxp : x ∉ p := fun ha => hx (hps ha)
  have hxq : x ∉ q := fun ha => hx (hqs ha)
  exact hpq (by simpa [hxp,hxq] using congrArg (fun t : Points => t.erase x) he)

theorem System.row_size (h : System V H) (hx : x ∉ S) :
    (row H S x).card * 2 ≤ S.card := by
  have he := card_biUnion (h.row_matching hx)
  have hs : (row H S x).biUnion id ⊆ S := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
    exact (mem_row.mp hp).1 hz
  rw [← sum_const_nat (s := row H S x) (f := fun p => (id p).card)
    (fun p hp => (mem_row.mp hp).2.1), ← he]
  exact card_le_card hs

theorem System.rows_disjoint (h : System V H) (hx : x ∉ S)
    (hne : x ≠ y) : Disjoint (row H S x) (row H S y) := by
  refine disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨hs,hc,ht⟩ := mem_row.mp hp
  have he := linear_iff_unique_pair.mp h.linear p hc _ ht _ (mem_row.mp hq).2.2
    (subset_insert _ _) (subset_insert _ _)
  have hm : x ∈ insert y p := he ▸ mem_insert_self x p
  exact hx (hs ((mem_insert.mp hm).resolve_left hne))

theorem System.row_unused (h : System V H) (hx : x ∉ S) {p : Points}
    (hp : p ∈ row H S x) : Free (restrict H S) p ∧
      ∀ e ∈ restrict H S, ¬ p ⊆ e := by
  obtain ⟨_,hc,ht⟩ := mem_row.mp hp
  refine ⟨(h.restrictTo S).small_free hc.le, ?_⟩
  intro e he hpe
  obtain ⟨he',hes⟩ := mem_restrict.mp he
  have eq := linear_iff_unique_pair.mp h.linear p hc _ ht _ he' (subset_insert _ _) hpe
  exact hx (hes (eq ▸ mem_insert_self x p))

theorem System.free_insert (h : System V H) (ht : T ⊆ S) :
    Free H (insert x T) ↔ Free H T ∧ Free (row H S x) T := by
  constructor
  · intro hf
    exact ⟨hf.subset (subset_insert _ _),
      fun p hp hpT => hf _ (mem_row.mp hp).2.2 (insert_subset_insert _ hpT)⟩
  · rintro ⟨hf,hr⟩ e he hes
    have hxe : x ∈ e := by
      by_contra hne
      exact hf _ he (fun y hy => (mem_insert.mp (hes hy)).resolve_left
        (by rintro rfl; exact hne hy))
    have hs : e.erase x ⊆ T := fun y hy =>
      (mem_insert.mp (hes (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    have hc : (e.erase x).card = 2 := by rw [card_erase_of_mem hxe, h.triple _ he]
    exact hr _ (mem_row.mpr ⟨hs.trans ht,hc,by rwa [insert_erase hxe]⟩) hs

theorem System.row_hits (h : System V H) (hs : S ⊆ V) (hv : x ∈ V) (hx : x ∉ S)
    (ht : T ⊆ S) (hf : Free H T) (hk : alpha V H ≤ T.card) :
    ∃ p ∈ row H S x, p ⊆ T := by
  by_contra! hn
  have he := (h.free_insert ht).mpr ⟨hf,hn⟩
  have hh := le_alpha (insert_subset hv (ht.trans hs)) he
  rw [card_insert_of_notMem (fun hxt => hx (ht hxt))] at hh
  omega

/-- A closed subsystem completes every pair inside its ground set. -/
def CompleteOn (H : Family) (W : Points) : Prop :=
  ∀ p ∈ W.powersetCard 2, ∃ x ∈ W, insert x p ∈ H

theorem System.complete_pair_bound (h : System V H) {W : Points}
    (hc : CompleteOn H W) (hs : S ⊆ W) (hf : Free H S) :
    S.card.choose 2 ≤ (W.card - S.card) * (S.card / 2) := by
  have hsub : S.powersetCard 2 ⊆ (W \ S).biUnion (row H S) := by
    intro p hp
    obtain ⟨hps,hp2⟩ := mem_powersetCard.mp hp
    obtain ⟨x,hx,he⟩ := hc p (mem_powersetCard.mpr ⟨hps.trans hs,hp2⟩)
    have hn : x ∉ S := fun hx' => hf _ he (insert_subset hx' hps)
    exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨hx,hn⟩,mem_row.mpr ⟨hps,hp2,he⟩⟩
  rw [← card_powersetCard, ← card_sdiff_of_subset hs, ← sum_const_nat (s := W \ S)
    (f := fun _ => S.card / 2) (m := S.card / 2) (fun _ _ => rfl)]
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  exact sum_le_sum fun x hx => Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
    (h.row_size (mem_sdiff.mp hx).2)

theorem System.plane_bound (h : System V H) {W : Points}
    (hc : CompleteOn H W) (hw : W.card = 9) (hs : S ⊆ W) (hf : Free H S) :
    S.card ≤ 4 := by
  by_contra! hn
  obtain ⟨T,ht,ht5⟩ := exists_subset_card_eq (show 5 ≤ S.card from hn)
  have hh := h.complete_pair_bound hc (ht.trans hs) (hf.subset ht)
  rw [ht5,hw] at hh
  exact (by decide : ¬ Nat.choose 5 2 ≤ (9 - 5) * (5 / 2)) hh

end A401266Lean
