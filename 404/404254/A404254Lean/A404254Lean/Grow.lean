import A404254Lean.Representatives

/-! Neighbourhood generation as an abstract list operation. No enumeration
of the actual levels is required for this proof of coverage. -/
namespace A404254Lean.Candidate
open Graph Finset
open scoped Classical
noncomputable section

def fresh (x : Candidate) : ℕ :=
  if x.vertices.card ∈ x.vertices then x.vertices.sup id + 1 else x.vertices.card

theorem fresh_notMem (x : Candidate) : x.fresh ∉ x.vertices := by
  unfold fresh
  split
  · intro h
    have e : x.vertices.sup id + 1 ≤ x.vertices.sup id := le_sup (f:=id) h
    omega
  · assumption

def child (x : Candidate) (X : Vertices) : Candidate :=
  ⟨x.graph.attach x.fresh X,insert x.fresh x.vertices⟩

def accepted (x : Candidate) (X : Vertices) : Prop :=
  ¬x.graph.tri X ∧ ¬x.graph.compl.tri (x.vertices \ X) ∧
  ∀ u ⊆ x.vertices, u.card = 6 → ¬x.graph.tri u → x.graph.hasEdge (u ∩ X)

def children (x : Candidate) : List Candidate :=
  (x.vertices.powerset.filter x.accepted).toList.map x.child

theorem mem_children {x y : Candidate} : y ∈ x.children ↔
    ∃ X ⊆ x.vertices, x.accepted X ∧ x.child X = y := by
  simp [children,and_assoc]

def grow (L : List Candidate) : List Candidate := keep (L.flatMap children)

theorem grow_represents {n : ℕ} {L : List Candidate}
    (h : represents n L) : represents (n+1) (grow L) := by
  apply keep_represents
  · intro y hy
    obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp hy
    obtain ⟨X,sub,a,rfl⟩ := mem_children.mp m
    obtain ⟨c,q⟩ := h.1 _ hx
    exact ⟨(card_insert_of_notMem x.fresh_notMem).trans (congrArg (·+1) c),
      (attach_iff q x.fresh_notMem sub).mpr a⟩
  · rintro ⟨G,t⟩ ⟨ct,a⟩
    change t.card = n+1 at ct
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < t.card by omega)
    have d : valid n ⟨G,t.erase v⟩ :=
      ⟨by change (t.erase v).card = n; rw [card_erase_of_mem hv,ct,Nat.add_sub_cancel],
       adm_sub a (erase_subset ..)⟩
    obtain ⟨x,hx,f,r,e⟩ := h.2.1 _ d
    change (t.erase v).image f = x.vertices at e
    have fresh' : x.fresh ∉ (t.erase v).image f := e.symm ▸ x.fresh_notMem
    obtain ⟨X,sub,g,r',e',a'⟩ := recover_admissible r hv fresh' a
    rw [e] at sub e' a'
    have b := (attach_iff (h.1 x hx).2 x.fresh_notMem sub).mp a'
    exact ⟨x.child X,List.mem_flatMap.mpr ⟨x,hx,mem_children.mpr ⟨X,sub,b,rfl⟩⟩,g,r',e'⟩

def initial : Candidate := ⟨Graph.empty,{0}⟩

theorem initial_represents : represents 1 [initial] := by
  refine ⟨?_,?_,by simp⟩
  · intro x m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨card_singleton _,adm_base ..⟩
  · rintro ⟨G,t⟩ ⟨c,_⟩
    change t.card = 1 at c
    obtain ⟨v,rfl⟩ := card_eq_one.mp c
    refine ⟨initial,List.mem_singleton_self _,fun _ => 0,⟨?_,?_⟩,by simp [initial]⟩
    · intro i hi j hj _
      exact (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm
    · intro i hi j hj
      rw [mem_singleton.mp hi,mem_singleton.mp hj]
      simp [initial,Graph.loop]

def level : ℕ → List Candidate
  | 0 => []
  | 1 => [initial]
  | n+2 => grow (level (n+1))

theorem all_levels (n : ℕ) : represents (n+1) (level (n+1)) := by
  induction n with
  | zero => exact initial_represents
  | succ n ih => exact grow_represents ih

def roots : List Candidate := (List.range 9).flatMap fun i => level (i+4)

theorem empty_limit (h : level 13 = []) (G : Graph) (s : Vertices)
    (c : s.card = 13) : ¬G.admissible s := by
  intro a
  obtain ⟨x,hx,_⟩ := (all_levels 12).2.1 ⟨G,s⟩ ⟨c,a⟩
  change x ∈ level 13 at hx
  simp [h] at hx

theorem root_coverage (h : level 13 = []) {G : Graph} {s : Vertices}
    (c : s.card = 18) (f : G.free s 5) (p : G.hits s 7) {v : ℕ} (hv : v ∈ s) :
    ∃ x ∈ roots, iso G x.graph (G.nbr s v) x.vertices := by
  obtain ⟨l,u⟩ := root_range c f p hv (empty_limit h)
  let i := (G.nbr s v).card - 4
  have e : (G.nbr s v).card = i + 4 := by unfold i; omega
  obtain ⟨x,hx,d⟩ := (all_levels (i+3)).2.1 ⟨G,G.nbr s v⟩
    ⟨e,(root_conditions c.ge f p hv).2.2⟩
  exact ⟨x,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),hx⟩,d⟩

end
end A404254Lean.Candidate
