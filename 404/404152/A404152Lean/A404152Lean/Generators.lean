import A404152Lean.RayGcd

/-! Primitive generators in the coordinates read by the search.
Zero extension and copying the last value keep all old entries. -/
namespace A404152Lean.Cone
open Finset
variable {ι : Type} {f : ι → Row ι} {x y : Point ι} {u : ι → ℤ}

def Generator (f : ι → Row ι) (x : Point ι) : Prop :=
  ∃ v : ι → ℤ, Reads f x v ∧ (∀ i, 0 ≤ v i) ∧ CoprimeEntries v

theorem CoprimeEntries.nonzero (p : CoprimeEntries u) : ∃ i, u i ≠ 0 := by
  by_contra! e
  have := p 2 (by decide) (fun i => by rw [e]; exact dvd_zero _)
  omega

theorem CoprimeEntries.prepend_value (p : CoprimeEntries u) (z : ℤ) :
    CoprimeEntries (prepend z u) :=
  fun d h div => p d h (fun i => div (some i))

theorem coprime_of_one (i : ι) (one : u i = 1) : CoprimeEntries u := by
  intro d h div
  have t := div i
  rw [one] at t
  exact le_antisymm (Int.le_of_dvd (by decide) t) (by omega)

theorem initial_generator {n : ℕ} (i : Fin n) : Generator cumulative (unit i) := by
  let v := fun j : Fin n => if i ≤ j then (1:ℤ) else 0
  refine ⟨v,?_,?_,coprime_of_one i (by simp [v])⟩
  · intro j; simp [cumulative_unit,v]
  · intro j; unfold v; split <;> decide

variable [DecidableEq ι]

theorem Generator.zero_extension (g : Generator f x) (a : Option ι) :
    Generator (extendRead a f) (base x) := by
  obtain ⟨v,r,p,c⟩ := g
  refine ⟨prepend 0 v,?_,?_,c.prepend_value _⟩
  · rintro (_ | i)
    · simp [extendRead,base,prepend]
    · simp only [extendRead,LinearMap.comp_apply,project_base,r i,prepend]
  · rintro (_ | i)
    · exact le_rfl
    · exact p i

theorem free_generator (f : ι → Row ι) :
    Generator (extendRead none f) (unit none) := by
  let v := prepend (1:ℤ) (fun _ : ι => (0:ℤ))
  refine ⟨v,?_,?_,coprime_of_one none rfl⟩
  · rintro (_ | i)
    · simp [extendRead,v,unit,prepend]
    · simp [first_free_coefficient,v,prepend]
  · rintro (_ | i)
    · exact zero_le_one
    · exact le_rfl

theorem Generator.copy_last (g : Generator f x) (i : ι) (last : f i x = x i) :
    Generator (extendRead (some i) f) (shift i x) := by
  obtain ⟨v,r,p,c⟩ := g
  refine ⟨prepend (v i) v,?_,?_,c.prepend_value _⟩
  · rintro (_ | j)
    · exact last.symm.trans (r i)
    · simp only [extendRead,LinearMap.comp_apply,project_shift,r j,prepend]
  · rintro (_ | j)
    · exact p i
    · exact p j

theorem lift_generators {R : Rays ι} (all : ∀ x ∈ R, Generator f x)
    (a : Option ι) (last : ∀ i, a = some i → ∀ x, f i x = x i) :
    ∀ y ∈ lift a R, Generator (extendRead a f) y := by
  intro y h
  rcases h with ⟨x,hx,rfl⟩ | h
  · exact (all x hx).zero_extension a
  · cases a with
    | none =>
      change y = unit none at h
      rw [h]; exact free_generator f
    | some i =>
      obtain ⟨x,hx,rfl⟩ := h
      exact (all x hx).copy_last i (last i rfl x)

omit [DecidableEq ι] in
theorem equation_integral (r : Reads f x u) (a b : Finset ι) :
    equation f a b x = (((∑ i ∈ a, u i) - ∑ i ∈ b, u i : ℤ) : ℚ) := by
  unfold Reads at r
  simp only [equation_apply,r,Int.cast_sub,Int.cast_sum]

omit [DecidableEq ι] in
theorem normalize_cross [Fintype ι] (gx : Generator f x) (gy : Generator f y)
    (a b : Finset ι) (p : 0 < equation f a b x) (q : equation f a b y < 0) :
    ∃ g : ℤ, 0 < g ∧ Generator f ((g : ℚ)⁻¹ • cross (equation f a b) x y) ∧
      ∀ z, Hull {((g : ℚ)⁻¹ • cross (equation f a b) x y)} z ↔
        Hull {cross (equation f a b) x y} z := by
  obtain ⟨u,r,nu,cu⟩ := gx
  obtain ⟨v,s,nv,_⟩ := gy
  have d := equation_integral r a b
  have e := equation_integral s a b
  rw [d] at p
  rw [e] at q
  obtain ⟨pos,c,n,t,h⟩ := cross_primitive r s d e (by exact_mod_cast p)
    (by exact_mod_cast q) nu nv cu.nonzero
  exact ⟨_,pos,⟨_,t,n,c⟩,h⟩

/- The sorted lists need only be permutations before removing duplicates. -/
omit [DecidableEq ι] in
theorem dedup_set {α : Type} [DecidableEq α] {xs ys : List α} (h : ys.Perm xs) :
    {u | u ∈ ys.dedup} = {u | u ∈ xs} := by
  ext u
  simp only [Set.mem_setOf_eq,List.mem_dedup,h.mem_iff]

omit [DecidableEq ι] in
theorem dedup_rays [DecidableEq (Point ι)] {xs ys : List (Point ι)} (h : ys.Perm xs)
    (x : Point ι) : Hull {u | u ∈ ys.dedup} x ↔ Hull {u | u ∈ xs} x := by
  rw [dedup_set h]

omit [DecidableEq ι] in
theorem dedup_layer [DecidableEq (Rays ι)] {xs ys : List (Rays ι)} (h : ys.Perm xs)
    (x : Point ι) : Represents {u | u ∈ ys.dedup} x ↔ Represents {u | u ∈ xs} x := by
  rw [dedup_set h]

end A404152Lean.Cone
