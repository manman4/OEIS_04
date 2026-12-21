import A401266Lean.TwinEnumeration

/-! Exchanging the roots and opposite endpoints together preserves the side data. No internal block contains both opposite endpoints. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace Sides
variable (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include s

theorem exchange : Sides V H b a d c X Y := by
  have ab : ({b,a} : Points) = {a,b} := insert_comm b a ∅
  have cd : ({d,c} : Points) = {c,d} := insert_comm d c ∅
  exact { left := s.right, right := s.left, edge := ab.symm ▸ s.edge,
          opposite := cd.symm ▸ s.opposite, first := s.second, second := s.first,
          rest := by rw [ab,cd,s.rest]
          eq := by rw [ab,s.eq]
          dis := s.dis, cx := s.cx, cy := s.cy, ends := by rw [cd]; exact s.ends
          ax := by rw [ab]; exact s.bx
          ay := by rw [ab]; exact s.byFree
          bx := by rw [ab]; exact s.ax
          byFree := by rw [ab]; exact s.ay }

theorem one_end (hd : D ∈ restrict H X) : ¬ (c ∈ D ∧ d ∈ D) :=
  fun e => (mem_filter.mp s.opposite).2 D (mem_restrict.mp hd).1
    (insert_subset e.1 (singleton_subset_iff.mpr e.2))

theorem orient_ends (hd : D ∈ restrict H X) :
    ∃ a' b' c' d', Sides V H a' b' c' d' X Y ∧
      ({a',b'} : Points) = {a,b} ∧ ({c',d'} : Points) = {c,d} ∧ d' ∈ X \ D := by
  by_cases m : d ∈ D
  · exact ⟨b,a,d,c,s.exchange,insert_comm b a ∅,insert_comm d c ∅,
      mem_sdiff.mpr ⟨s.ends (by simp),fun n => s.one_end hd ⟨n,m⟩⟩⟩
  · exact ⟨a,b,c,d,s,rfl,rfl,mem_sdiff.mpr ⟨s.ends (by simp),m⟩⟩

include h hv
theorem only_gap (hp : U ∈ unused H X) : U = {c,d} := by
  obtain ⟨p,_⟩ := mem_filter.mp hp
  obtain ⟨sub,num⟩ := mem_powersetCard.mp p
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp num
  have o : Oriented V H a b c d X Y := Or.inl s
  have xx := sub (mem_insert_self _ _)
  have yy : y ∈ X := sub (by simp)
  have u : ({x,y} : Points) ∈ unused H V := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨sub.trans o.inside,num⟩,(mem_filter.mp hp).2⟩
  have my := (h.unused_iff (o.inside xx)).mpr u
  have mx := (h.unused_iff (o.inside yy)).mpr (by rw [show ({y,x} : Points) = {x,y} from insert_comm _ _ ∅]; exact u)
  have xl := (o.low_iff xx).mp (mem_erase.mp (h.hole_support hv (o.inside yy) mx)).2
  have yl := (o.low_iff yy).mp (mem_erase.mp (h.hole_support hv (o.inside xx) my)).2
  exact eq_of_subset_of_card_le (insert_subset xl (singleton_subset_iff.mpr yl))
    (by rw [num,(mem_powersetCard.mp (mem_filter.mp s.opposite).1).2])

end Sides

end A401266Lean
