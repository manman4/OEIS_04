import A404152Lean.Extension

/-! A take-or-skip formulation of the increasing-index extension search. -/
namespace A404152Lean
open Finset

def Reaches (A : Finset ℤ) : List ℤ → Prop
  | [] => 29 ≤ A.card
  | y :: ys => 29 ≤ A.card ∨
      (29 ≤ A.card + (y :: ys).length ∧
        ((y ∉ A ∧ Allowed A y ∧ Reaches (insert y A) ys) ∨ Reaches A ys))

def CanExtend (A : Finset ℤ) (xs : List ℤ) : Prop :=
  ∃ B, A ⊆ B ∧ B ⊆ A ∪ xs.toFinset ∧ 29 ≤ B.card ∧ ¬ Has B 6

variable {A B P : Finset ℤ} {xs : List ℤ} {x m : ℤ}

theorem CanExtend.enough (h : CanExtend A xs) : 29 ≤ A.card + xs.length := by
  obtain ⟨B,_,b,k,_⟩ := h
  exact k.trans ((card_le_card b).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (List.toFinset_card_le xs) _)))

theorem allowed_persistent (a : A ⊆ B) (bad : ¬ Allowed A x) : ¬ Allowed B x := by
  intro u
  apply bad
  intro V i
  obtain ⟨v,c⟩ := mem_powersetCard.mp i
  exact u _ (mem_powersetCard.mpr ⟨v.trans a,c⟩)

theorem extend_cons (bad : ¬ Has A 6) :
    CanExtend A (x::xs) ↔
      (x ∉ A ∧ Allowed A x ∧ CanExtend (insert x A) xs) ∨ CanExtend A xs := by
  have eq : A ∪ (x::xs).toFinset = insert x A ∪ xs.toFinset := by
    ext; simp
  have sub : A ∪ xs.toFinset ⊆ A ∪ (x::xs).toFinset := by
    rw [eq]; exact union_subset_union (subset_insert _ _) Subset.rfl
  constructor
  · rintro ⟨V,s,t,c,g⟩
    by_cases i : x ∈ V ∧ x ∉ A
    · have a := insert_subset_iff.mpr ⟨i.1,s⟩
      exact Or.inl ⟨i.2,(allowed_iff bad i.2).mpr (fun u => g (u.mono a)),
        V,a,by rwa [← eq],c,g⟩
    · refine Or.inr ⟨V,s,?_,c,g⟩
      intro y hy
      have j := t hy
      simp only [mem_union,List.mem_toFinset,List.mem_cons] at j ⊢
      rcases j with j | rfl | j
      · exact Or.inl j
      · exact Or.inl (by by_contra n; exact i ⟨hy,n⟩)
      · exact Or.inr j
  · rintro (⟨_,_,V,s,t,c,g⟩ | ⟨V,s,t,c,g⟩)
    · exact ⟨V,(subset_insert _ _).trans s,by rwa [eq],c,g⟩
    · exact ⟨V,s,t.trans sub,c,g⟩

theorem reaches_iff (bad : ¬ Has A 6) : Reaches A xs ↔ CanExtend A xs := by
  induction xs generalizing A with
  | nil =>
    rw [Reaches]
    exact ⟨fun c => ⟨A,Subset.rfl,subset_union_left,c,bad⟩,
      fun h => by simpa using h.enough⟩
  | cons x xs ih =>
    rw [Reaches]
    constructor
    · rintro (c | ⟨_,r⟩)
      · exact ⟨A,Subset.rfl,subset_union_left,c,bad⟩
      apply (extend_cons bad).mpr
      rcases r with ⟨n,u,h⟩ | h
      · exact Or.inl ⟨n,u,(ih ((allowed_iff bad n).mp u)).mp h⟩
      · exact Or.inr ((ih bad).mp h)
    · intro h
      refine Or.inr ⟨h.enough,?_⟩
      rcases (extend_cons bad).mp h with ⟨n,u,r⟩ | r
      · exact Or.inl ⟨n,u,(ih ((allowed_iff bad n).mp u)).mpr r⟩
      · exact Or.inr ((ih bad).mpr r)

/-- Finite checks for a single terminal ray, expressed on its positive coordinates. -/
structure Rejected (P : Finset ℤ) : Prop where
  size : P.card = 15
  pos : Positive P
  bounded : ∀ x ∈ P, x ≤ 128
  noSix : ¬ Has P 6
  small : limit P ≤ 128
  exhausted : ¬ Reaches P (choices P).toList

theorem rejected_excludes (r : Normalized A) (hm : 0 < m)
    (s : scale m P ⊆ A) (t : Rejected P) : False := by
  obtain ⟨_,sub,b⟩ := r.from_ray hm s t.pos t.small
  apply t.exhausted
  exact (reaches_iff t.noSix).mpr
    ⟨A,sub,by simpa using r.in_choices sub b,r.size.ge,r.bad⟩

end A404152Lean
