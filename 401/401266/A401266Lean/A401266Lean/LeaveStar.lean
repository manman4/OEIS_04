import A401266Lean.Extensions
import A401266Lean.LeaveCycle

/-! Three unused pairs on four points force a unique centre. -/

namespace A401266Lean
open Finset

structure BadSixteen (V : Points) (H : Family) : Prop where
  sys : System V H
  size : V.card = 16
  small : alpha V H ≤ 6

variable {V Q : Points} {H : Family} {x a b c d : ℕ}

theorem Link.within (h : Link V H x a) (hx : x ∈ Q) (ha : a ∈ Q) :
    ({x,a} : Points) ∈ unused H Q :=
  mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr ha),
    card_eq_two.mpr ⟨_,_,h.ne,rfl⟩⟩,(mem_filter.mp h).2⟩

theorem BadSixteen.forced_leaf_block (bad : BadSixteen V H)
    (xa : Link V H x a) (xb : Link V H x b) (ab : a ≠ b)
    (cv : c ∈ V) (xc : x ≠ c) (ac : a ≠ c) (bc : b ≠ c)
    (third : Link V H x c ∨ Link V H a c) : ({a,b,c} : Points) ∈ H := by
  let Q : Points := {x,a,b,c}
  have hq : Q ⊆ V := insert_subset xa.left (insert_subset xa.flip.left
    (insert_subset xb.flip.left (singleton_subset_iff.mpr cv)))
  have hc : Q.card = 4 := by simp [Q,xa.ne,xb.ne,xc,ab,ac,bc]
  have ha := xa.within (Q:=Q) (by simp [Q]) (by simp [Q])
  have hb := xb.within (Q:=Q) (by simp [Q]) (by simp [Q])
  have lt : 3 ≤ (unused H Q).card := by
    have hn : ({x,a} : Points) ≠ {x,b} := by
      intro he
      have hm : a ∈ ({x,b} : Points) := he ▸ (by simp : a ∈ ({x,a} : Points))
      simp [xa.ne.symm,ab] at hm
    obtain ⟨p,hp,hcp⟩ : ∃ p ∈ unused H Q, c ∈ p := by
      rcases third with h|h
      · exact ⟨_,h.within (by simp [Q]) (by simp [Q]),by simp⟩
      · exact ⟨_,h.within (by simp [Q]) (by simp [Q]),by simp⟩
    have pa : ({x,a} : Points) ≠ p := by rintro rfl; simp [xc.symm,ac.symm] at hcp
    have pb : ({x,b} : Points) ≠ p := by rintro rfl; simp [xc.symm,bc.symm] at hcp
    have he : ({({x,a} : Points),{x,b},p} : Family).card = 3 :=
      card_eq_three.mpr ⟨_,_,_,hn,pa,pb,rfl⟩
    exact he ▸ card_le_card (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hp)))
  have nf : ¬ Free H Q := fun hf => (by
    have := bad.sys.sixteen_pairs bad.size bad.small hq hc hf
    omega)
  unfold Free at nf
  push Not at nf
  obtain ⟨t,ht,hs⟩ := nf
  have ht3 := bad.sys.triple _ ht
  have nx : x ∉ t := by
    intro hx
    have na : a ∉ t := fun h => (mem_filter.mp xa).2 _ ht
      (insert_subset hx (singleton_subset_iff.mpr h))
    have nb : b ∉ t := fun h => (mem_filter.mp xb).2 _ ht
      (insert_subset hx (singleton_subset_iff.mpr h))
    have hsub : t ⊆ {x,c} := by
      intro y hy
      have := hs hy
      simp only [Q,mem_insert,mem_singleton] at this ⊢
      grind only
    have he := card_le_card hsub
    rw [card_eq_two.mpr ⟨_,_,xc,rfl⟩] at he
    omega
  have hsub : t ⊆ {a,b,c} := fun y hy =>
    (mem_insert.mp (hs hy)).resolve_left (fun he => nx (he ▸ hy))
  rwa [← eq_of_subset_of_card_le hsub (by
    rw [card_eq_three.mpr ⟨_,_,_,ab,ac,bc,rfl⟩,ht3])]

theorem BadSixteen.leaves (bad : BadSixteen V H)
    (xa : Link V H x a) (xb : Link V H x b) (xc : Link V H x c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ({a,b,c} : Points) ∈ H :=
  bad.forced_leaf_block xa xb ab xc.flip.left xc.ne ac bc (.inl xc)

theorem BadSixteen.no_path (bad : BadSixteen V H)
    (xa : Link V H x a) (xb : Link V H x b) (ac : Link V H a c)
    (ab : a ≠ b) (xc : x ≠ c) (bc : b ≠ c) : False := by
  have ht := bad.forced_leaf_block xa xb ab ac.flip.left xc ac.ne bc (.inr ac)
  exact (mem_filter.mp ac).2 _ ht (insert_subset_insert _ (by simp))

end A401266Lean
