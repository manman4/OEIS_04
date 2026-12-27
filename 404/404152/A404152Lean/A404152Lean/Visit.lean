import A404152Lean.Children
import A404152Lean.Selection

/-! A set-valued recursive visit. A dimension bound supplies the recursion
depth. The optional additional filter is separated from the rational geometry. -/
namespace A404152Lean.Cone

variable {ι : Type} [Fintype ι]
abbrev Layer (ι : Type) := Set (Rays ι)

structure FilterRule (ι : Type) [Fintype ι] where
  allowed : Point ι → Prop
  keep : Rays ι → Prop
  safe : ∀ {R x}, Valid R → allowed x → Interior x → Hull R x → keep R

def unrestricted (ι : Type) [Fintype ι] : FilterRule ι :=
  ⟨fun _ => True,fun _ => True,fun _ _ _ _ => trivial⟩

variable {R S : Rays ι} {x : Point ι} {N : Normalizer ι} {cs : Groups ι}
  {F : FilterRule ι} {d : ℕ}

noncomputable def visit (N : Normalizer ι) (F : FilterRule ι) (cs : Groups ι) :
    ℕ → Rays ι → Layer ι
  | 0, _ => ∅
  | d+1, R => {S | F.keep R ∧
      match select R cs none with
      | none => S = R
      | some b => ∃ L ∈ b, Covered (child N R L) ∧ S ∈ visit N F cs d (child N R L)}

theorem visit_sound (v : Valid R) (i : S ∈ visit N F cs d R) :
    Valid S ∧ (∀ z, Hull S z → Hull R z) ∧ Ready S cs := by
  induction d generalizing R with
  | zero => exact (show False from i).elim
  | succ d ih =>
    rw [visit,Set.mem_setOf_eq] at i
    obtain ⟨_,j⟩ := i
    cases e : select R cs none with
    | none =>
      rw [e] at j
      change S = R at j
      subst S
      exact ⟨v,fun _ h => h,(select_none _ _ _ e).2⟩
    | some b =>
      rw [e] at j
      obtain ⟨L,_,_,k⟩ := j
      obtain ⟨w,s,t⟩ := ih (child_valid v N L) k
      exact ⟨w,fun z h => ((child_exact v N L z).mp (s _ h)).1,t⟩

theorem visit_complete (v : Valid R) (a : F.allowed x)
    (p : Interior x) (m : Models x cs) (h : Hull R x) (fuel : dim R < d) :
    ∃ S ∈ visit N F cs d R, Hull S x := by
  induction d generalizing R with
  | zero => omega
  | succ d ih =>
    have ok := F.safe v a p h
    cases e : select R cs none with
    | none =>
      refine ⟨R,?_,h⟩
      rw [visit,Set.mem_setOf_eq,e]
      exact ⟨ok,rfl⟩
    | some b =>
      have s : Selected R cs b := (select_some _ _ _ _ e).resolve_left (by simp)
      obtain ⟨L,i,eq⟩ := s.meets v.reg v.live h p m
      obtain ⟨c,u⟩ := child_survives v N h eq p
      have lt := child_smaller v N (s.mixed i)
      obtain ⟨T,t,q⟩ := ih (child_valid v N L) u (by omega)
      refine ⟨T,?_,q⟩
      rw [visit,Set.mem_setOf_eq,e]
      exact ⟨ok,L,i,c,t⟩

noncomputable def run (N : Normalizer ι) (F : FilterRule ι) (cs : Groups ι)
    (input : Layer ι) : Layer ι :=
  {S | ∃ R ∈ input, S ∈ visit N F cs (dim R + 1) R}

def Represents (input : Layer ι) (x : Point ι) : Prop := ∃ R ∈ input, Hull R x

theorem run_iff {input : Layer ι} (v : ∀ R ∈ input, Valid R)
    (a : F.allowed x) (p : Interior x) :
    Represents (run N F cs input) x ↔ Represents input x ∧ Models x cs := by
  constructor
  · rintro ⟨S,⟨R,i,j⟩,s⟩
    obtain ⟨_,sub,t⟩ := visit_sound (v R i) j
    exact ⟨⟨R,i,sub _ s⟩,t.models s⟩
  · rintro ⟨⟨R,i,h⟩,m⟩
    obtain ⟨S,j,u⟩ := visit_complete (N := N) (v R i) a p m h (Nat.lt_succ_self (dim R))
    exact ⟨S,⟨R,i,j⟩,u⟩

theorem run_valid {input : Layer ι} (v : ∀ R ∈ input, Valid R)
    (i : S ∈ run N F cs input) : Valid S := by
  obtain ⟨R,j,t⟩ := i
  exact (visit_sound (v R j) t).1

theorem run_union (N : Normalizer ι) (F : FilterRule ι) (cs : Groups ι)
    (U V : Layer ι) : run N F cs (U ∪ V) = run N F cs U ∪ run N F cs V := by
  ext S
  constructor
  · rintro ⟨R,i,h⟩
    exact i.elim (fun a => Or.inl ⟨R,a,h⟩) (fun b => Or.inr ⟨R,b,h⟩)
  · rintro (⟨R,i,h⟩ | ⟨R,i,h⟩)
    · exact ⟨R,Or.inl i,h⟩
    · exact ⟨R,Or.inr i,h⟩

theorem run_empty (N : Normalizer ι) (F : FilterRule ι) (cs : Groups ι) :
    run N F cs ∅ = ∅ := by
  ext S
  simp [run]

end A404152Lean.Cone
