import A401266Lean.ThreeLinks

/-! Lifting isolation through the deleted point by excluding a four-point cover. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable {D p q r : Points} {a b c d : ℕ}
variable (h : System V H)
include h

theorem five_after_isolated (hv : V.card = 11) (hc : H.card = 6)
    (hd : ∀ y ∈ V, degree H y ≤ 2) (hi : Isolated H D) :
    FiveCore (V \ D) (H.erase D) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← h.remove_isolated hi]
    exact h.restrictTo _
  · rw [card_sdiff_of_subset (h.inside _ hi.1),hv,h.triple _ hi.1]
  · rw [card_erase_of_mem hi.1,hc]
  · intro y hy
    apply le_trans _ (hd _ (mem_sdiff.mp hy).1)
    exact card_le_card (filter_subset_filter _ (erase_subset D H))

theorem four_point_cover (hd : degree H x = 3)
    (hp : p ∈ row H (V.erase x) x) (hq : q ∈ row H (V.erase x) x)
    (hr : r ∈ row H (V.erase x) x) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (ap : a ∈ p) (bq : b ∈ q) (dr : d ∈ r) (dd : d ∈ D)
    (cov : Covers ((restrict H (V.erase x)).erase D) {a,b,c}) :
    V.card ≤ alpha V H + 4 := by
  have e : ({p,q,r} : Family) = row H (V.erase x) x := by
    apply eq_of_subset_of_card_le (insert_subset hp (insert_subset hq (singleton_subset_iff.mpr hr)))
    rw [h.row_degree,hd,card_eq_three.mpr ⟨_,_,_,pq,pr,qr,rfl⟩]
  have cover : Covers H {d,a,b,c} := by
    apply h.cover_rows (x:=x)
    · intro t ht
      by_cases ne : t = D
      · exact ⟨d,ne.symm ▸ dd,by simp⟩
      obtain ⟨z,hz,hm⟩ := cov t (mem_erase.mpr ⟨ne,ht⟩)
      exact ⟨z,hz,mem_insert_of_mem hm⟩
    · rw [← e]
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact ⟨a,ap,by simp⟩
      · exact ⟨b,bq,by simp⟩
      · exact ⟨d,dr,by simp⟩
  have := h.cover_lower cover
  have := card_insert_le d {a,b,c}
  have := card_insert_le a {b,c}
  have he := card_insert_le b {c}
  rw [card_singleton] at he
  omega

theorem lift_isolation (hv : V.card = 12) (ha : alpha V H ≤ 7)
    (hx : x ∈ V) (hd : degree H x = 3) (hc : (restrict H (V.erase x)).card = 6)
    (cap : ∀ y ∈ V.erase x, degree (restrict H (V.erase x)) y ≤ 2)
    (hi : Isolated (restrict H (V.erase x)) D) : Isolated H D := by
  let W := V.erase x \ D
  have core := (h.restrictTo _).five_after_isolated (by rw [card_erase_of_mem hx,hv]) hc cap hi
  obtain ⟨f,l,m⟩ := Five.model core
  have obs : Five.Obstruction W D (row H (V.erase x) x) l := by
    refine ⟨(h.row_degree x).trans hd,fun _ hp => (mem_row.mp hp).2.1,
      h.row_matching (notMem_erase _ _),?_,?_,fun _ hz => m.code hz,m.inj,?_⟩
    · intro p hp
      obtain ⟨z,hz,nd⟩ := not_subset.mp ((h.row_unused (notMem_erase _ _) hp).2 D hi.1)
      exact ⟨z,hz,mem_sdiff.mpr ⟨(mem_row.mp hp).1 hz,nd⟩⟩
    · intro p hp hn z hz
      exact mem_sdiff.mpr ⟨(mem_row.mp hp).1 hz,fun hm => hn ⟨z,mem_inter.mpr ⟨hz,hm⟩⟩⟩
    intro p hp q hq r hr pq pr qr dr a ap aw b bq bw
    have ne : a ≠ b := fun eq => disjoint_left.mp
      (h.row_matching (notMem_erase _ _) hp hq pq) ap (eq.symm ▸ bq)
    apply (m.failure aw bw ne).mpr
    rintro ⟨c,_,cov⟩
    obtain ⟨d,dm⟩ := dr
    obtain ⟨dr,dd⟩ := mem_inter.mp dm
    have := h.four_point_cover hd hp hq hr pq pr qr ap bq dr dd cov
    omega
  refine ⟨(mem_restrict.mp hi.1).1,?_⟩
  intro t ht nt
  rcases h.block_or_pair x ht with hk|⟨p,hp,rfl⟩
  · exact hi.2 _ hk nt
  exact missed_disjoint hi.1 (notMem_erase _ _) (fun hm => by
    obtain ⟨_,q,hq,hit⟩ := mem_reached.mp hm
    exact obs.avoids hq hit) hp

end System

end A401266Lean
