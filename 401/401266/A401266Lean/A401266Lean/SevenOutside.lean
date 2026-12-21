import A401266Lean.DropPoint

/-! Three designated pairs among seven outside points. Different pairs are allowed to carry the same label. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

structure SevenOutside (V T : Points) (H D : Family) (W : Points) : Prop where
  sub : W ⊆ V \ T
  seven : W.card = 7
  pairs : PairsOn W D
  three : D.card = 3
  full : ∀ x ∈ W, (row H T x).card = 7
  label : ∀ p ∈ D, ∃ z ∈ T, p ∈ row H (V \ T) z ∧ ∀ x ∈ p, omitted H T x = {z}
  exactPairs : ∀ p ∈ unused (restrict H (V \ T)) (V \ T), p ⊆ W ↔ p ∈ D
  spare : (unused (restrict H (V \ T)) (V \ T) \ D).card = 1

theorem System.seven_outside (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (hs : T ⊆ V) (ht : T.card = 15) (hq : ¬ deficient23 V H ⊆ T)
    (hb : (restrict H T).card ≤ 16) :
    ∃ D W, SevenOutside V T H D W := by
  let S := V \ T
  let L := unused (restrict H S) S
  have sz : S.card = 8 := by unfold S; rw [card_sdiff_of_subset hs,hv,ht]
  obtain ⟨_,_,m,all,_,one⟩ := h.split_rows hv hc hs ht hq hb
  have lc : L.card = 4 := by
    have := m.union_card
    rw [all,sz] at this
    change 8 = L.card * 2 at this
    omega
  have sub : unused H S ⊆ L := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,fun t he => hn t (mem_restrict.mp he).1⟩
  obtain ⟨x,hx,full,hit⟩ := drop_point m (h.fifteen_balance hv hc hs ht).2.2.2.1 one sub
  obtain ⟨y,_,_,he⟩ := m.partner all hx
  let D := L.erase {x,y}
  have sel (p : Points) (hp : p ∈ L) : p ⊆ S.erase x ↔ p ∈ D := by
    constructor
    · intro ss
      exact mem_erase.mpr ⟨fun e => (mem_erase.mp (ss (show x ∈ p by rw [e]; simp))).1 rfl,hp⟩
    · intro hd z hz
      refine mem_erase.mpr ⟨?_,m.sub p hp hz⟩
      rintro rfl
      exact disjoint_left.mp (m.sep hp he (mem_erase.mp hd).1) hz (mem_insert_self _ _)
  have ds : D ⊆ L := erase_subset _ _
  have dc : D.card = 3 := by unfold D; rw [card_erase_of_mem he,lc]
  refine ⟨D,S.erase x,erase_subset _ _,by rw [card_erase_of_mem hx,sz],
    ⟨fun p hp => (sel p (ds hp)).mpr hp,fun p hp => m.size _ (ds hp),
      fun _ hp _ hq => m.sep (ds hp) (ds hq)⟩,dc,full,?_,sel,?_⟩
  · intro p hp
    have sp := (sel p (ds hp)).mpr hp
    obtain ⟨z,hz,hm⟩ := h.outside_label (ds hp) (fun hu =>
      (mem_erase.mp (sp (hit p hu))).1 rfl)
    have hz' : z ∈ T := by
      by_contra hn
      exact (mem_sdiff.mp hz).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,hn⟩)
    exact ⟨z,hz',hm,fun a ha => h.shared_label sdiff_disjoint ht hz' hm ha (full a (sp ha))⟩
  · change (L \ D).card = 1
    rw [card_sdiff_of_subset ds,lc,dc]

end A401266Lean
