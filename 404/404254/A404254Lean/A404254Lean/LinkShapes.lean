import A404254Lean.CloseEnds

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}

structure PathSix (G : Graph) (L : Vertices) (f : ℕ → ℕ) : Prop where
  mem : ∀ u ≤ 5, f u ∈ L
  inj : ∀ u ≤ 5, ∀ v ≤ 5, f u = f v → u = v
  allV : (range 6).image f = L
  adj : ∀ u ≤ 5, ∀ v ≤ 5, G.adj (f u) (f v) ↔ u+1 = v ∨ v+1 = u

theorem Leaves.pathSix (p : G.Leaves L i j) (e : ¬G.adj i j) :
    ∃ f, G.PathSix L f := by
  have h : p.close.adj i j := .inr (.inl ⟨rfl,rfl⟩)
  obtain ⟨a,c,m,n⟩ := (p.closeRegular e).cycle_from p.a p.b h (by decide : 1 ≤ 5) p.six
  let b := fun u : ℕ => if u = 5 then 0 else u + 1
  let f := fun u => a (b u)
  have val (u : ℕ) (d : u ≤ 5) : b u ≤ 5 := by unfold b; split <;> omega
  have mem (u : ℕ) (d : u ≤ 5) : f u ∈ L := c.mem _ (val _ d)
  have inj (u : ℕ) (d : u ≤ 5) (v : ℕ) (r : v ≤ 5) (q : f u = f v) : u = v := by
    have eq := c.inj _ (val _ d) _ (val _ r) q
    unfold b at eq
    split at eq <;> split at eq <;> omega
  refine ⟨f,mem,inj,?_,?_⟩
  · apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun u r => mem _ (Nat.le_of_lt_succ (mem_range.mp r))
    rw [card_image_of_injOn (by
      intro u d v r
      exact inj u (Nat.le_of_lt_succ (mem_range.mp d)) v (Nat.le_of_lt_succ (mem_range.mp r))),
      p.six,card_range]
  intro u d v r
  have ai (l : ℕ) (hl : l ≤ 5) : a l = i ↔ l = 0 :=
    ⟨fun q => c.inj _ hl _ (by decide : 0 ≤ 5) (q.trans m.symm),fun q => q.symm ▸ m⟩
  have aj (l : ℕ) (hl : l ≤ 5) : a l = j ↔ l = 1 :=
    ⟨fun q => c.inj _ hl _ (by decide : 1 ≤ 5) (q.trans n.symm),fun q => q.symm ▸ n⟩
  have cut (l : ℕ) (hl : l ≤ 5) (o : ℕ) (ho : o ≤ 5) :
      G.adj (a l) (a o) ↔ p.close.adj (a l) (a o) ∧
        ¬(l = 0 ∧ o = 1) ∧ ¬(l = 1 ∧ o = 0) := by
    constructor
    · intro q
      refine ⟨.inl q,?_,?_⟩
      · rintro ⟨rfl,rfl⟩
        exact e (by simpa [m,n] using q)
      · rintro ⟨rfl,rfl⟩
        exact e (by simpa [m,n] using G.symm q)
    rintro ⟨q,g,h'⟩
    exact q.resolve_right (by rw [ai l hl,aj o ho,aj l hl,ai o ho]; exact not_or.mpr ⟨g,h'⟩)
  unfold f
  rw [cut _ (val _ d) _ (val _ r),c.adj _ (val _ d) _ (val _ r)]
  unfold b
  split <;> split <;> omega

theorem SixLink.linkShapes (g : G.SixLink s x L D) :
    (∃ f, G.CycleOrder L 5 f) ∨
    (∃ i j, G.Leaves L i j ∧ G.adj i j ∧ G.nbr L i = {j} ∧ G.nbr L j = {i} ∧
      ∃ f, G.CycleOrder (L \ {i,j}) 3 f) ∨ (∃ f, G.PathSix L f) := by
  rcases g.leaf_cases with r|⟨i,j,p⟩
  · exact .inl (r.cycle_order (by decide : 1 ≤ 5) g.six)
  by_cases e : G.adj i j
  · exact .inr (.inl ⟨i,j,p,e,p.splitEdge e⟩)
  exact .inr (.inr (p.pathSix e))

end A404254Lean.Graph
