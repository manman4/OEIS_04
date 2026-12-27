import A404152Lean.Signs

/-! Clause selection. A finished clause contains an identically zero row.
An unfinished clause branches on all, and only, its mixed rows. -/
namespace A404152Lean.Cone

abbrev Group (ι : Type) := List (Row ι)
abbrev Groups (ι : Type) := List (Group ι)
variable {ι : Type} {R S : Rays ι} {c : Group ι} {cs : Groups ι}
  {x : Point ι} {L : Row ι}

def Done (R : Rays ι) (c : Group ι) : Prop := ∃ L ∈ c, Vanishes R L
def Ready (R : Rays ι) (cs : Groups ι) : Prop := ∀ c ∈ cs, Done R c
def Models (x : Point ι) (cs : Groups ι) : Prop := ∀ c ∈ cs, ∃ L ∈ c, L x = 0

theorem Ready.models (a : Ready R cs) (h : Hull R x) : Models x cs := by
  intro c i
  obtain ⟨L,j,v⟩ := a _ i
  exact ⟨L,j,h.vanish v⟩

theorem Ready.inherit (a : Ready R cs) (h : ∀ z ∈ S, Hull R z) : Ready S cs := by
  intro c i
  obtain ⟨L,j,v⟩ := a _ i
  exact ⟨L,j,vanishes_child v h⟩

theorem mixed_prefix {T : Rays ι} (s : T ⊆ R) (a : Mixed T L) : Mixed R L := by
  obtain ⟨⟨u,i,p⟩,v,j,q⟩ := a
  exact ⟨⟨u,s i,p⟩,v,s j,q⟩

theorem mixed_not_zero (a : Mixed R L) : ¬ Vanishes R L := by
  obtain ⟨u,i,p⟩ := a.1
  exact fun v => p.ne' (v u i)

noncomputable def options (R : Rays ι) (c : Group ι) : Group ι := by
  classical
  exact c.filter (fun L => decide (Mixed R L))

theorem mem_options : L ∈ options R c ↔ L ∈ c ∧ Mixed R L := by
  classical
  simp [options]

def Selected (R : Rays ι) (cs : Groups ι) (b : Group ι) : Prop :=
  ∃ c ∈ cs, ¬ Done R c ∧ b = options R c

theorem Selected.mixed {b : Group ι} (a : Selected R cs b) (i : L ∈ b) :
    Mixed R L := by
  obtain ⟨_,_,_,rfl⟩ := a
  exact (mem_options.mp i).2

theorem Selected.meets [Fintype ι] {b : Group ι} (a : Selected R cs b)
    (r : Regular R) (v : Live R) (h : Hull R x) (p : Interior x) (m : Models x cs) :
    ∃ L ∈ b, L x = 0 := by
  obtain ⟨c,i,n,rfl⟩ := a
  obtain ⟨L,j,e⟩ := m _ i
  exact ⟨L,mem_options.mpr ⟨j,necessary_signs r v h p e (fun d => n ⟨L,j,d⟩)⟩,e⟩

/-- None corresponds to the initial sentinel, prior to recording any complete group. -/
def Improve (R : Rays ι) (c : Group ι) (old : Option (Group ι)) : Prop :=
  ¬ Done R c ∧ ∀ b, old = some b → (options R c).length < b.length

theorem skip_prefix (R : Rays ι) (head tail best : Group ι)
    (b : best.length ≤ (options R head).length) :
    ¬ Improve R (head ++ tail) (some best) := by
  classical
  intro improve
  have h := improve.2 best rfl
  have e : options R (head ++ tail) = options R head ++ options R tail := by
    simp [options]
  rw [e,List.length_append] at h
  omega

noncomputable def select (R : Rays ι) :
    Groups ι → Option (Group ι) → Option (Group ι)
  | [], old => old
  | c :: rest, old => by
    classical
    exact if Improve R c old then
      if (options R c).length ≤ 2 then some (options R c)
      else select R rest (some (options R c))
    else select R rest old

private theorem keep_tail {b : Group ι} (s : Selected R cs b) :
    Selected R (c::cs) b := by
  obtain ⟨u,i,t⟩ := s
  exact ⟨u,List.mem_cons_of_mem c i,t⟩

theorem select_some (R : Rays ι) (cs : Groups ι) (old : Option (Group ι))
    (b : Group ι) (e : select R cs old = some b) :
    old = some b ∨ Selected R cs b := by
  classical
  induction cs generalizing old with
  | nil => exact Or.inl e
  | cons c rest ih =>
    rw [select] at e
    by_cases h : Improve R c old
    · rw [if_pos h] at e
      have now : some (options R c) = some b → Selected R (c :: rest) b := by
        intro eq
        exact ⟨c,by simp,h.1,(Option.some.inj eq).symm⟩
      right
      split at e
      · exact now e
      · exact (ih _ e).elim now keep_tail
    · rw [if_neg h] at e
      exact (ih _ e).imp_right keep_tail

theorem select_none (R : Rays ι) (cs : Groups ι) (old : Option (Group ι))
    (e : select R cs old = none) : old = none ∧ Ready R cs := by
  classical
  induction cs generalizing old with
  | nil => exact ⟨e,by simp [Ready]⟩
  | cons c rest ih =>
    rw [select] at e
    by_cases h : Improve R c old
    · rw [if_pos h] at e
      split at e
      · contradiction
      · have := (ih _ e).1; contradiction
    · rw [if_neg h] at e
      obtain ⟨rfl,t⟩ := ih _ e
      refine ⟨rfl,?_⟩
      intro u i
      rcases List.mem_cons.mp i with rfl | j
      · by_contra n
        exact h ⟨n,by simp⟩
      · exact t _ j

end A404152Lean.Cone
