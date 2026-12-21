import A401266Lean.ShapeMarks

/-! Growing a row by increasing internal pair indices reaches every eligible matching. The two anchor partners are then chosen from the complement of its support. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}
variable {L : Points}

inductive Grow (pool : Family) (index : Points → ℕ) : ℕ → Family → Prop where
  | stop : Grow pool index 0 ∅
  | step {p N k} (hp : p ∈ pool) (first : ∀ q ∈ N, index p < index q)
      (sep : ∀ q ∈ N, Disjoint p q) (rest : Grow pool index k N) :
      Grow pool index (k+1) (insert p N)

theorem grow (idx : Points → ℕ) (inj : Set.InjOn idx G) (sub : M ⊆ G)
    (pairs : PairsOn X M) : Grow G idx M.card M := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    by_cases em : M = ∅
    · subst M; exact .stop
    obtain ⟨p,hp,least⟩ := exists_min_image M idx (nonempty_iff_ne_empty.mpr em)
    have recu := ih (M.erase p) (erase_ssubset hp) ((erase_subset _ _).trans sub)
      (show PairsOn X (M.erase p) from
        ⟨fun _ t => pairs.sub _ (mem_erase.mp t).2,fun _ t => pairs.size _ (mem_erase.mp t).2,
        fun _ t _ u => pairs.sep (mem_erase.mp t).2 (mem_erase.mp u).2⟩)
    have pos := card_pos.mpr (show M.Nonempty from ⟨p,hp⟩)
    have done := Grow.step (sub hp)
      (fun q hq => lt_of_le_of_ne (least q (mem_erase.mp hq).2)
        (fun eq => (mem_erase.mp hq).1 (inj (sub (mem_erase.mp hq).2) (sub hp) eq.symm)))
      (fun _ hq => pairs.sep hp (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm) recu
    rwa [insert_erase hp,card_erase_of_mem hp,Nat.sub_add_cancel pos] at done

theorem Pattern.generated (m : Pattern Y (restrict H Y) D E w L) (s : Sides V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) (hc : H.card = 83) (hx : x ∈ kept D E w)
    (idx : Points → ℕ) (inj : Set.InjOn idx (unused (restrict H X) X)) :
    Grow (unused (restrict H X) X) idx (if x = w then 3 else 2) (row H X x) ∧
    ∃ l ∈ X, ∃ r ∈ X, l ∉ (row H X x).biUnion id ∧ r ∉ (row H X x).biUnion id ∧ l ≠ r ∧
      row H (base a b X) x = insert {a,l} (insert {b,r} (row H X x)) := by
  obtain ⟨pairs,sub,_,rest⟩ := s.route_choice h hv hc (m.1 hx)
  have g := grow idx inj sub pairs
  refine ⟨?_,rest⟩
  split
  · subst x
    rwa [(m.internal s h hv hc).2] at g
  · rename_i ne
    rwa [(m.internal s h hv hc).1 x ((mem_insert.mp hx).resolve_left ne)] at g

end LastShapes

end A401266Lean
