import A404254Lean.NonedgePair

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
variable {f : ℕ → ℕ}

variable {H : Graph}

namespace Chart
variable (r : G.Chart s f)
include r

theorem extraOnly (sub : ∀ {x y}, x ∈ s → y ∈ s → G.adj x y → H.adj x y)
    (free : H.free s 4) (m : i ∈ base) (n : j ∈ base)
    (e : H.adj (f i) (f j)) (off : ¬I.adj i j) : j = opposite i := by
  have d : i ≠ j := fun h => ne e (congrArg f h)
  by_contra no
  obtain ⟨h,c⟩ := r.commonClique m n d off no
  obtain ⟨u,v,diff,t'⟩ := card_eq_two.mp h
  have both (w : ℕ) (a' : w ∈ ({u,v} : Vertices)) :
      w ∈ H.nbr s (f i) ∧ H.adj (f j) w := by
    rw [← t'] at a'
    obtain ⟨u',v'⟩ := mem_inter.mp a'
    obtain ⟨l,q'⟩ := mem_filter.mp u'
    exact ⟨mem_filter.mpr ⟨l,sub (r.onBase m) l q'⟩,sub (r.onBase n) l (mem_filter.mp v').2⟩
  obtain ⟨um,ju⟩ := both u (by simp)
  obtain ⟨vm,jv⟩ := both v (by simp)
  have uv : G.adj u v := by
    rw [t'] at c
    exact c (by simp) (by simp) diff
  exact (free_three_iff.mp (nbr_free (r.onBase m) free))
    ⟨_,mem_filter.mpr ⟨r.onBase n,e⟩,_,um,_,vm,ju,jv,
      sub (mem_filter.mp um).1 (mem_filter.mp vm).1 uv⟩

theorem extraMatching (sub : ∀ {x y}, x ∈ s → y ∈ s → G.adj x y → H.adj x y)
    (free : H.free s 4) (m : x ∈ s) (n : y ∈ s) (l : z ∈ s)
    (a' : H.adj x y) (b' : H.adj x z) (u' : ¬G.adj x y) (v' : ¬G.adj x z) : y = z := by
  obtain ⟨i,h,rfl⟩ := r.indexOf m
  obtain ⟨j,t',rfl⟩ := r.indexOf n
  obtain ⟨k,d,rfl⟩ := r.indexOf l
  have e := r.extraOnly sub free h t' a' (fun w' => u' ((r.chartEdge h t').mpr w'))
  have q' := r.extraOnly sub free h d b' (fun w' => v' ((r.chartEdge h d).mpr w'))
  exact congrArg f (e.trans q'.symm)

end Chart
end A404254Lean.Graph
