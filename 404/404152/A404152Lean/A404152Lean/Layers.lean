import A404152Lean.Lift

/-! Preservation of the cone invariants and the passage between two
successive layers. Only clauses containing the new coordinate need be added. -/
namespace A404152Lean.Cone
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R : Rays ι}

theorem lift_valid (v : Valid R) (a : Option ι) : Valid (lift a R) := by
  constructor
  · refine ⟨lift_nn v.reg a,?_⟩
    intro x y hx hy nn
    apply (lift_exact v.reg a _).mpr
    refine ⟨nn,?_⟩
    have q := proj_nn a nn
    rw [map_sub] at q ⊢
    exact v.reg.subtract ((lift_exact v.reg a _).mp hx).2 ((lift_exact v.reg a _).mp hy).2 q
  · intro y h
    rcases h with ⟨x,i,rfl⟩ | h
    · obtain ⟨j,p⟩ := v.live _ i
      exact ⟨some j,mem_supp.mpr (show 0 < x j from mem_supp.mp p)⟩
    · cases a with
      | none =>
        change y = unit none at h
        rw [h]
        exact ⟨none,mem_supp.mpr (by simp [unit])⟩
      | some i =>
        obtain ⟨u,j,rfl⟩ := h
        obtain ⟨k,p⟩ := v.live _ j
        have q := mem_supp.mp p
        by_cases e : i = k
        · subst k
          exact ⟨none,mem_supp.mpr q⟩
        · exact ⟨some k,mem_supp.mpr (by simpa [shift,e] using q)⟩
  · apply (v.finite.image base).union
    cases a with
    | none => exact Set.finite_singleton _
    | some i => exact v.finite.image (shift i)

def expand (a : Option ι) (input : Layer ι) : Layer (Option ι) :=
  lift a '' input

theorem expanded_iff (a : Option ι) {input : Layer ι}
    (v : ∀ R ∈ input, Valid R) {x : Point (Option ι)} (p : Interior x) :
    Represents (expand a input) x ↔ Represents input (project a x) := by
  constructor
  · rintro ⟨_,⟨R,i,rfl⟩,h⟩
    exact ⟨R,i,((lift_exact (v R i).reg a _).mp h).2⟩
  · rintro ⟨R,i,h⟩
    exact ⟨_,⟨R,i,rfl⟩,(lift_exact (v R i).reg a _).mpr ⟨fun j => (p j).le,h⟩⟩

theorem next_layer (a : Option ι) {input : Layer ι} (v : ∀ R ∈ input, Valid R)
    (N : Normalizer (Option ι)) (F : FilterRule (Option ι)) (cs : Groups (Option ι))
    {x : Point (Option ι)} (ok : F.allowed x) (p : Interior x) :
    Represents (run N F cs (expand a input)) x ↔
      Represents input (project a x) ∧ Models x cs := by
  have w : ∀ S ∈ expand a input, Valid S := by
    rintro _ ⟨R,i,rfl⟩
    exact lift_valid (v R i) _
  rw [run_iff w ok p,expanded_iff a v p]

omit [Fintype ι] in
theorem inherited_rows (a : Option ι) (cs : Groups ι) (x : Point (Option ι)) :
    Models x (cs.map (List.map fun L => L.comp (project a))) ↔
      Models (project a x) cs := by
  constructor
  · intro m c i
    obtain ⟨_,j,e⟩ := m _ (List.mem_map_of_mem (f := List.map fun L : Row ι =>
      L.comp (project a)) i)
    obtain ⟨L,u,rfl⟩ := List.mem_map.mp j
    exact ⟨L,u,e⟩
  · rintro m _ j
    obtain ⟨c,i,rfl⟩ := List.mem_map.mp j
    obtain ⟨L,u,e⟩ := m _ i
    exact ⟨L.comp (project a),List.mem_map.mpr ⟨_,u,rfl⟩,e⟩

end A404152Lean.Cone
