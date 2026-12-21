import A401266Lean.ZeroInThirteen

/-! Removing an isolated block and a point of degree zero leaves a complete triple system on nine points. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

structure NineCore (S : Points) (H : Family) (b : ℕ) (D P : Points) : Prop where
  order : S.card = 13
  size : (restrict H S).card = 13
  base : b ∈ S
  zero : degree (restrict H S) b = 0
  iso : Isolated (restrict H S) D
  rest : P = (S \ D).erase b
  nine : P.card = 9
  used : unused (restrict H P) P = ∅
  reg : ∀ z ∈ P, degree (restrict H S) z = 4

theorem System.nine_core (h : System V H) {S : Points} {b : ℕ}
    (sc : S.card = 13) (sa : alpha S (restrict H S) ≤ 7)
    (kc : (restrict H S).card = 13) (bs : b ∈ S) (db : degree (restrict H S) b = 0) :
    ∃ D P, NineCore S H b D P := by
  let K := restrict H S
  have g : System S K := h.restrictTo _
  obtain ⟨D,hi⟩ := (g.thirteen_regular_or_isolated sc sa kc).resolve_left
    (fun reg => by have := reg b bs; change degree K b = 0 at db; omega)
  have nb (t : Points) (ht : t ∈ K) : b ∉ t := by
    intro hm
    have pos : 0 < degree K b := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,hm⟩⟩
    exact (Nat.ne_of_gt pos) db
  let P := (S \ D).erase b
  have ps : P ⊆ S := (erase_subset _ _).trans sdiff_subset
  have pc : P.card = 9 := by
    unfold P
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨bs,nb D hi.1⟩),
      card_sdiff_of_subset (g.inside _ hi.1),sc,g.triple _ hi.1]
  have eq : restrict H P = K.erase D := by
    rw [← restrict_again H ps,← g.remove_isolated hi]
    ext t
    rw [mem_restrict (H:=K) (W:=P),mem_restrict (H:=K) (W:=S \ D)]
    exact ⟨fun m => ⟨m.1,m.2.trans (erase_subset _ _)⟩,fun m => ⟨m.1,
      fun _ hz => mem_erase.mpr ⟨fun e => nb _ m.1 (e ▸ hz),m.2 hz⟩⟩⟩
  have ct : (restrict H P).card = 12 := by
    rw [eq,card_erase_of_mem hi.1,show K.card = 13 from kc]
  have sy := h.restrictTo P
  have used := sy.pair_count
  rw [pc,ct,show Nat.choose 9 2 = 36 by decide] at used
  have cap (z : ℕ) (hz : z ∈ P) : degree (restrict H P) z ≤ 4 := by
    have := sy.degree_bound hz
    omega
  have reg := sy.regular_when_full cap (by rw [pc,ct])
  refine ⟨D,P,sc,kc,bs,db,hi,rfl,pc,card_eq_zero.mp (by omega),?_⟩
  intro z hz
  have nd := (mem_sdiff.mp (mem_erase.mp hz).2).2
  have star : degree K z = degree (restrict H P) z := by
    rw [eq]
    unfold degree
    congr 1
    ext t
    simp only [mem_filter,mem_erase]
    exact ⟨fun m => ⟨⟨fun he => nd (he ▸ m.2),m.1⟩,m.2⟩,fun m => ⟨m.1.2,m.2⟩⟩
  exact star.trans (reg _ hz)

namespace NineCore
variable {S D P : Points} {b : ℕ} (g : NineCore S H b D P)
include g

theorem parts (hx : x ∈ P) : x ∈ S ∧ x ∉ D ∧ x ≠ b := by
  rw [g.rest] at hx
  obtain ⟨ne,hm⟩ := mem_erase.mp hx
  exact ⟨(mem_sdiff.mp hm).1,(mem_sdiff.mp hm).2,ne⟩

theorem side (hs : x ∈ S) (hn : x ∉ P) : x = b ∨ x ∈ D := by
  by_contra! he
  apply hn
  rw [g.rest]
  exact mem_erase.mpr ⟨he.1,mem_sdiff.mpr ⟨hs,he.2⟩⟩

end NineCore

end A401266Lean
