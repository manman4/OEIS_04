import A401266Lean.CheckTriangles
import A401266Lean.RouteNormalize

/-! The least key among the four allowed images is characterized by the implementation's column tests, with the full comparison retained for diagonal ties. Equal filters also preserve multiplicities under projection. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace CheckOrders
open SevenRoutes
variable {t z : Table}

theorem first_lt (h : t.u.l < z.u.l) : t.key < z.key :=
  List.Lex.rel (List.Lex.rel (show 2048 + t.u.l < 2048 + z.u.l by omega))

theorem second_le (h : t.key ≤ t.back.key) : t.v.l ≤ t.w.l := by
  by_contra! bad
  exact (not_lt_of_ge h) (List.Lex.cons (List.Lex.rel
    (List.Lex.rel (show 2048 + t.w.l < 2048 + t.v.l by omega))))

def least (k : ℕ) (t : Table) :=
  let u := if k = 4 then t.front else t.back
  t.key ≤ t.flip.key ∧ t.key ≤ u.key ∧ t.key ≤ u.flip.key

theorem equivalent (k : ℕ) (ne : t.distinct) : Ordered k t ↔ least k t := by
  by_cases h : k = 4
  · simp only [Ordered,least,if_pos h]
    constructor
    · rintro ⟨p,q,_,le⟩
      exact ⟨(first_lt (z := t.flip) p).le,(first_lt (z := t.front) q).le,le⟩
    · rintro ⟨p,q,r⟩
      exact ⟨lt_of_le_of_ne (Table.first_le p) ne.1,
        lt_of_le_of_ne (Table.first_le q) ne.2.2.1,Table.first_le r,r⟩
  · simp only [Ordered,least,if_neg h]
    constructor
    · rintro ⟨p,q⟩
      have lt : t.key < t.back.key := List.Lex.cons (List.Lex.rel
        (List.Lex.rel (show 2048 + t.v.l < 2048 + t.w.l by omega)))
      exact ⟨(first_lt (z := t.flip) p).le,lt.le,(first_lt (z := t.back.flip) p).le⟩
    · rintro ⟨p,q,_⟩
      exact ⟨lt_of_le_of_ne (Table.first_le p) ne.1,
        lt_of_le_of_ne (second_le q) ne.2.2.2.2.1⟩

theorem same_counts (k : ℕ) (rows : List Table) (ne : ∀ t ∈ rows, t.distinct)
    {α : Type} [DecidableEq α] (project : Table → α) (out : α) :
    letI := Classical.propDecidable
    ((rows.filter fun t => decide (Ordered k t)).map project).count out =
      ((rows.filter fun t => decide (least k t)).map project).count out := by
  classical
  have eq : (rows.filter fun t => decide (Ordered k t)) =
      (rows.filter fun t => decide (least k t)) := by
    apply List.filter_congr
    intro t ht
    simp only [equivalent k (ne t ht)]
  rw [eq]

end CheckOrders

end A401266Lean
