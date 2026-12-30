import A404254Lean.PentagonLinks

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

def step5 (i : ℕ) := (i+1)%5

theorem stepBound (i : ℕ) : step5 i ≤ 4 := by unfold step5; omega

theorem CycleOrder.ringStep (c : G.CycleOrder L 4 a) (h : i ≤ 4) :
    G.adj (a i) (a (step5 i)) := (c.adj _ h _ (stepBound i)).mpr (by unfold step5; omega)

structure Belt (G : Graph) (s : Vertices) (p : ℕ) (a b : ℕ → ℕ) : Prop where
  g : G.Reduced s
  center : p ∈ s
  ring : G.CycleOrder (G.nbr s p) 4 a
  other : ∀ i ≤ 4, b i ≠ p ∧
    G.nbr s (a i) ∩ G.nbr s (a (step5 i)) = {p,b i}

theorem Reduced.makeBelt (g : G.Reduced s) (m : p ∈ s) (c : G.CycleOrder (G.nbr s p) 4 a) :
    ∃ b, G.Belt s p a b := by
  have pick (i : ℕ) : ∃ v, i ≤ 4 → v ≠ p ∧
      G.nbr s (a i) ∩ G.nbr s (a (step5 i)) = {p,v} := by
    by_cases d : i ≤ 4
    · obtain ⟨u,h⟩ := mem_filter.mp (c.mem _ d)
      obtain ⟨w,l⟩ := mem_filter.mp (c.mem _ (stepBound i))
      obtain ⟨x,y,n,e⟩ := card_eq_two.mp (g.twoFaces u w (c.ringStep d))
      have t : p ∈ G.nbr s (a i) ∩ G.nbr s (a (step5 i)) :=
        mem_inter.mpr ⟨mem_filter.mpr ⟨m,G.symm h⟩,mem_filter.mpr ⟨m,G.symm l⟩⟩
      rw [e,mem_insert,mem_singleton] at t
      rcases t with rfl|rfl
      · exact ⟨y,fun _ => ⟨n.symm,e⟩⟩
      · exact ⟨x,fun _ => ⟨n,e.trans (pair_comm ..)⟩⟩
    exact ⟨0,fun h => False.elim (d h)⟩
  exact ⟨fun i => Classical.choose (pick i),g,m,c,fun i => Classical.choose_spec (pick i)⟩

namespace Belt
variable (r : G.Belt s p a b)
include r

theorem inner (h : i ≤ 4) : a i ∈ s ∧ G.adj p (a i) := mem_filter.mp (r.ring.mem _ h)

theorem outer (h : i ≤ 4) :
    b i ∈ s ∧ G.adj (a i) (b i) ∧ G.adj (a (step5 i)) (b i) ∧ ¬G.adj p (b i) := by
  have m : b i ∈ G.nbr s (a i) ∩ G.nbr s (a (step5 i)) := by simp [(r.other _ h).2]
  obtain ⟨d,e⟩ := mem_inter.mp m
  obtain ⟨w,l⟩ := mem_filter.mp d
  have q' := (mem_filter.mp e).2
  exact ⟨w,l,q',fun t' => (r.g.local_bound r.center).1
    ⟨_,r.ring.mem _ h,_,r.ring.mem _ (stepBound i),_,mem_filter.mpr ⟨w,t'⟩,
      r.ring.ringStep h,l,q'⟩⟩

theorem outerStep (h : i ≤ 4) : G.adj (b i) (b (step5 i)) := by
  have m := stepBound i
  have n := stepBound (step5 i)
  obtain ⟨f,c⟩ := r.g.allPentagons (r.inner m).1
  obtain ⟨t,e⟩ := r.inner h
  obtain ⟨w,l⟩ := r.inner n
  obtain ⟨j',j₁,j₂,_⟩ := r.outer h
  obtain ⟨k',k₁,k₂,_⟩ := r.outer m
  have diff : a i ≠ a (step5 (step5 i)) := by
    intro eq
    have d := r.ring.inj _ h _ n eq
    unfold step5 at d
    omega
  exact c.fivePath (mem_filter.mpr ⟨j',j₂⟩) (mem_filter.mpr ⟨t,G.symm (r.ring.ringStep h)⟩)
    (mem_filter.mpr ⟨r.center,G.symm (r.inner m).2⟩) (mem_filter.mpr ⟨w,r.ring.ringStep m⟩)
    (mem_filter.mpr ⟨k',k₁⟩) (G.symm j₁) (G.symm e) l k₂
    (r.other _ h).1 diff (r.other _ m).1.symm

end Belt
end A404254Lean.Graph
