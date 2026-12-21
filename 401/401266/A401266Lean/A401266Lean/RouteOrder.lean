import A401266Lean.RouteDetection

/-! Normalization of the three numbered rows. The two partners are encoded by their singleton masks, followed by the ordered internal edge masks. The anchor offsets are constant within each column. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace SevenRoutes

structure Code where
  l : ℕ
  r : ℕ
  tail : List ℕ
  deriving DecidableEq

def Code.flip (p : Code) : Code := ⟨p.r,p.l,p.tail⟩
def Code.key (p : Code) : List ℕ := (2048 + p.l) :: (4096 + p.r) :: p.tail

structure Table where
  u : Code
  v : Code
  w : Code
  deriving DecidableEq

namespace Table

def flip (t : Table) : Table := ⟨t.u.flip,t.v.flip,t.w.flip⟩
def front (t : Table) : Table := ⟨t.v,t.u,t.w⟩
def back (t : Table) : Table := ⟨t.u,t.w,t.v⟩
def key (t : Table) : List (List ℕ) := [t.u.key,t.v.key,t.w.key]

def distinct (t : Table) : Prop :=
  t.u.l ≠ t.u.r ∧ t.v.l ≠ t.v.r ∧
  t.u.l ≠ t.v.l ∧ t.u.r ≠ t.v.r ∧ t.v.l ≠ t.w.l ∧ t.v.r ≠ t.w.r

theorem first_le {t z : Table} (cmp : t.key ≤ z.key) : t.u.l ≤ z.u.l := by
  by_contra! h
  have lt : 2048 + z.u.l < 2048 + t.u.l := by omega
  exact (not_lt_of_ge cmp) (List.Lex.rel (List.Lex.rel lt))

theorem type_one (t : Table) (sep : t.distinct) :
    ∃ z ∈ ({t,t.flip,t.front,t.front.flip} : Finset Table),
      z.u.l < z.u.r ∧ z.u.l < z.v.l ∧ z.u.l ≤ z.v.r ∧
      z.key ≤ z.front.flip.key := by
  let F : Finset Table := {t,t.flip,t.front,t.front.flip}
  obtain ⟨z,hz,least⟩ := exists_min_image F key ⟨t,by simp [F]⟩
  have props : z.flip ∈ F ∧ z.front ∈ F ∧ z.front.flip ∈ F ∧
      z.u.l ≠ z.u.r ∧ z.u.l ≠ z.v.l := by
    simp only [F,mem_insert,mem_singleton] at hz
    unfold distinct at sep
    rcases hz with rfl|rfl|rfl|rfl <;> simp [F,front,flip,Code.flip] <;> grind
  obtain ⟨hf,hs,hb,nl,nv⟩ := props
  exact ⟨z,hz,lt_of_le_of_ne (first_le (least _ hf)) nl,
    lt_of_le_of_ne (first_le (least _ hs)) nv,first_le (least _ hb),least _ hb⟩

theorem other_types (t : Table) (sep : t.distinct) :
    ∃ z ∈ ({t,t.flip,t.back,t.back.flip} : Finset Table),
      z.u.l < z.u.r ∧ z.v.l < z.w.l := by
  rcases lt_or_gt_of_ne sep.1 with p|p
  · rcases lt_or_gt_of_ne sep.2.2.2.2.1 with q|q
    · exact ⟨t,by simp,p,q⟩
    · exact ⟨t.back,by simp,p,q⟩
  · rcases lt_or_gt_of_ne sep.2.2.2.2.2 with q|q
    · exact ⟨t.flip,by simp,p,q⟩
    · exact ⟨t.back.flip,by simp,p,q⟩

end Table
end SevenRoutes

end A401266Lean
