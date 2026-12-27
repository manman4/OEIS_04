import A404152Lean.Initial

/-! Adjoining a coordinate in difference space. With no anchor the new
coordinate is free. With anchor i the old difference i is split in two. -/
namespace A404152Lean.Cone
variable {ι : Type} [DecidableEq ι] {R : Rays ι}

/-- Merge the two pieces, or drop the free coordinate. -/
def project (a : Option ι) : Point (Option ι) →ₗ[ℚ] Point ι where
  toFun y j := y (some j) + if a = some j then y none else 0
  map_add' x y := by
    ext j
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' t x := by
    ext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> ring

def base : Point ι →ₗ[ℚ] Point (Option ι) where
  toFun x := fun o => o.elim 0 x
  map_add' x y := by ext j; cases j <;> simp
  map_smul' t x := by ext j; cases j <;> simp

def shift (i : ι) : Point ι →ₗ[ℚ] Point (Option ι) where
  toFun x := fun o => o.elim (x i) (fun j => if i = j then 0 else x j)
  map_add' x y := by
    ext j; cases j with
    | none => rfl
    | some j => by_cases h : i = j <;> simp [h]
  map_smul' t x := by
    ext j; cases j with
    | none => rfl
    | some j => by_cases h : i = j <;> simp [h]

theorem project_base (a : Option ι) (x : Point ι) : project a (base x) = x := by
  ext j; simp [project,base]

theorem project_shift (i : ι) (x : Point ι) : project (some i) (shift i x) = x := by
  ext j
  by_cases h : i = j
  · subst j; simp [project,shift]
  · simp [project,shift,h]

theorem shift_zero {i : ι} {x : Point ι} (h : x i = 0) : shift i x = base x := by
  ext j
  cases j with
  | none => exact h
  | some j =>
    by_cases e : i = j
    · subst j; simp [shift,base,h]
    · simp [shift,base,e]

theorem proj_nn (a : Option ι) {x : Point (Option ι)} (h : NN x) : NN (project a x) := by
  intro j
  exact add_nonneg (h (some j)) (by split; exact h none; exact le_rfl)

theorem proj_interior (a : Option ι) {x : Point (Option ι)} (h : Interior x) :
    Interior (project a x) := by
  intro j
  exact add_pos_of_pos_of_nonneg (h (some j)) (by split; exact (h none).le; exact le_rfl)

def lift (a : Option ι) (R : Rays ι) : Rays (Option ι) :=
  base '' R ∪ match a with
    | none => {unit none}
    | some i => shift i '' R

theorem proj_ray (a : Option ι) {y : Point (Option ι)} (i : y ∈ lift a R) :
    Hull R (project a y) := by
  rcases i with ⟨u,j,rfl⟩ | i
  · rw [project_base]; exact .ray j
  · cases a with
    | none =>
      change y = unit none at i
      have e : project (none : Option ι) (unit none) = 0 := by ext j; simp [project,unit]
      rw [i,e]; exact .zero
    | some k =>
      obtain ⟨u,j,rfl⟩ := i
      rw [project_shift]; exact .ray j

theorem lift_nn (r : Regular R) (a : Option ι) (y : Point (Option ι))
    (i : y ∈ lift a R) : NN y := by
  rcases i with ⟨u,j,rfl⟩ | i
  · intro k
    cases k with
    | none => exact le_rfl
    | some k => exact r.nonneg _ j k
  · cases a with
    | none =>
      change y = unit none at i
      exact initial_nn _ ⟨none,i.symm⟩
    | some k =>
      obtain ⟨u,j,rfl⟩ := i
      intro w
      cases w with
      | none => exact r.nonneg _ j k
      | some w =>
        change 0 ≤ if k = w then 0 else u w
        split
        · exact le_rfl
        · exact r.nonneg _ j w

theorem lift_free {y : Point (Option ι)} (p : NN y) (h : Hull R (project none y)) :
    Hull (lift none R) y := by
  have l : Hull (lift none R) (base (project none y)) :=
    h.map base (fun _ i => .ray (Or.inl ⟨_,i,rfl⟩))
  have eq : base (project none y) + y none • unit none = y := by
    ext j
    cases j <;> simp [base,project,unit]
  rw [← eq]
  exact l.add (.mul (p none) (.ray (Or.inr rfl)))

theorem lift_split (i : ι) {y : Point (Option ι)} (p : NN y)
    (h : Hull R (project (some i) y)) : Hull (lift (some i) R) y := by
  let x := project (some i) y
  have l : Hull (lift (some i) R) (base x) :=
    h.map base (fun _ j => .ray (Or.inl ⟨_,j,rfl⟩))
  have u : Hull (lift (some i) R) (shift i x) :=
    h.map (shift i) (fun _ j => .ray (Or.inr ⟨_,j,rfl⟩))
  have xi : x i = y (some i) + y none := by simp [x,project]
  have b : y none ≤ x i := by rw [xi]; exact le_add_of_nonneg_left (p _)
  obtain ⟨t,lo,hi,e⟩ : ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ t * x i = y none := by
    by_cases a : 0 < x i
    · exact ⟨_,div_nonneg (p none) a.le,(div_le_iff₀ a).mpr (by simpa using b),div_mul_cancel₀ _ a.ne'⟩
    · exact ⟨0,le_rfl,zero_le_one,by rw [zero_mul]; exact le_antisymm (p _) (b.trans (le_of_not_gt a))⟩
  have eq : (1-t) • base x + t • shift i x = y := by
    ext j
    cases j with
    | none => simpa [base,shift] using e
    | some j =>
      by_cases a : i = j
      · subst j
        change (1 - t) * x i + t * (if i = i then 0 else x i) = y (some i)
        rw [if_pos rfl,mul_zero,add_zero,sub_mul,one_mul,e,xi,add_sub_cancel_right]
      · have xj : x j = y (some j) := by simp [x,project,a]
        simp [base,shift,a,xj]
        ring
  have both := (Hull.mul (sub_nonneg.mpr hi) l).add (.mul lo u)
  rwa [eq] at both

theorem lift_exact (r : Regular R) (a : Option ι) (y : Point (Option ι)) :
    Hull (lift a R) y ↔ NN y ∧ Hull R (project a y) := by
  refine ⟨fun h => ⟨h.nn (lift_nn r a),h.map (project a) (fun _ i => proj_ray a i)⟩,?_⟩
  rintro ⟨p,h⟩
  cases a with
  | none => exact lift_free p h
  | some i => exact lift_split i p h

end A404152Lean.Cone
