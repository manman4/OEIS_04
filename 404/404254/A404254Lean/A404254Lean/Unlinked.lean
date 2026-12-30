import A404254Lean.CanExtend

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

def unlinked (G : Graph) (x y : ℕ) : Graph where
  adj i j := G.adj i j ∧ ¬(i=x ∧ j=y) ∧ ¬(i=y ∧ j=x)
  symm := fun h => ⟨G.symm h.1,fun a => h.2.2 ⟨a.2,a.1⟩,fun a => h.2.1 ⟨a.2,a.1⟩⟩
  loop i h := G.loop i h.1

theorem unlinked_off (hx : x ∉ s) (hy : y ∉ s) (G : Graph) (i : ℕ) :
    (G.unlinked x y).nbr s i = G.nbr s i := by
  ext j
  by_cases m : j ∈ s
  · have a : j ≠ x := fun e => hx (e ▸ m)
    have b : j ≠ y := fun e => hy (e ▸ m)
    simp [nbr,unlinked,m,a,b]
  · simp [nbr,m]

theorem unlinked_on (hx : x ∉ s) (hy : y ∉ s) (G : Graph) :
    Relabel G (G.unlinked x y) s id := by
  refine ⟨fun _ _ _ _ h => h,?_⟩
  intro i hi j _
  have a : i ≠ x := fun e => hx (e ▸ hi)
  have b : i ≠ y := fun e => hy (e ▸ hi)
  simp [unlinked,a,b]

noncomputable def pool (G : Graph) (s : Vertices) (x y : ℕ) : Vertices :=
  s.filter (fun i => ¬(G.adj x y ∧ G.adj x i ∧ G.adj y i))

theorem pool_masks (G : Graph) (s : Vertices) (x y : ℕ) :
    G.pool s x y = s \ (if G.adj x y then G.nbr s x ∩ G.nbr s y else ∅) := by
  ext i
  by_cases e : G.adj x y <;> simp [pool,e,nbr]
  tauto

theorem unlinked_thin (hx : x ∉ s) (hy : y ∉ s) (h : t ⊆ s) :
    ¬G.tri (insert x (insert y t)) ↔
      t ⊆ G.pool s x y ∧ ¬(G.unlinked x y).tri (insert x (insert y t)) := by
  have nx : x ∉ t := fun a => hx (h a)
  have ny : y ∉ t := fun a => hy (h a)
  have r := unlinked_on nx ny G
  have e := r.triangles
  have a := (r.sub (G.nbr_subset t x)).independent
  have b := (r.sub (G.nbr_subset t y)).independent
  rw [image_id] at e a b
  have z : ¬(G.unlinked x y).adj x y := fun q => q.2.1 ⟨rfl,rfl⟩
  have q : t ⊆ G.pool s x y ↔ (G.adj x y → ¬(G.nbr t x ∩ G.nbr t y).Nonempty) := by
    constructor
    · rintro u l ⟨i,hi⟩
      obtain ⟨d,f⟩ := mem_inter.mp hi
      exact (mem_filter.mp (u (mem_filter.mp d).1)).2 ⟨l,(mem_filter.mp d).2,(mem_filter.mp f).2⟩
    · intro u i m
      refine mem_filter.mpr ⟨h m,?_⟩
      rintro ⟨l,d,f⟩
      exact u l ⟨i,mem_inter.mpr ⟨mem_filter.mpr ⟨m,d⟩,mem_filter.mpr ⟨m,f⟩⟩⟩
  rw [pair_thin,pair_thin,unlinked_off nx ny,unlinked_off nx ny,e,a,b,q]
  tauto

end A404254Lean.Graph
