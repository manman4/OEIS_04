import A404254Lean.NoSquare
import A404254Lean.NoSixRing

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {f : ℕ → ℕ}

namespace PathSix
variable (p : G.PathSix L f)
include p

theorem pathIndex (m : t ∈ L) : ∃ r ≤ 5, t = f r := by
  rw [← p.allV] at m
  obtain ⟨r,h,rfl⟩ := mem_image.mp m
  exact ⟨r,Nat.le_of_lt_succ (mem_range.mp h),rfl⟩

theorem pathList : G.EdgeList L 5 f (fun i => f (i+1)) := by
  refine ⟨fun r h => ⟨p.mem r (by omega),p.mem (r+1) (by omega),
    (p.adj _ (by omega) _ (by omega)).mpr (.inl rfl)⟩,?_⟩
  intro u v m n h
  obtain ⟨a,r,rfl⟩ := p.pathIndex m
  obtain ⟨b,q,rfl⟩ := p.pathIndex n
  rcases (p.adj _ r _ q).mp h with e|e
  · subst b; exact ⟨a,by omega,.inl ⟨rfl,rfl⟩⟩
  subst a; exact ⟨b,by omega,.inr ⟨rfl,rfl⟩⟩

theorem pathOwner (g : G.SixLink s x L D) (r : ℕ) (h : r < 5) :
    ∃ z, G.Sole L D z (f r) (f (r+1)) :=
  g.everySole p.pathList (p.mem _ (by omega)) (p.mem _ (by omega))
    ((p.adj r (by omega) (r+1) (by omega)).mpr (.inl rfl))

theorem pathNe (a b : ℕ) (m : a ≤ 5) (n : b ≤ 5) (d : a ≠ b) : f a ≠ f b :=
  fun e => d (p.inj _ m _ n e)

theorem twoInside (g : G.SixLink s x L D) (r : ℕ) (h : r ≤ 3) :
    2 ≤ (G.nbr L (f (r+1))).card ∧ ∃ u ∈ G.nbr D (f (r+1)), ∃ v ∈ G.nbr D (f (r+1)),
      u ≠ v ∧ (G.nbr L (f (r+1)) ∩ G.nbr L u).Nonempty ∧
      (G.nbr L (f (r+1)) ∩ G.nbr L v).Nonempty := by
  obtain ⟨u,a⟩ := p.pathOwner g r (by omega)
  obtain ⟨v,b⟩ := p.pathOwner g (r+1) (by omega)
  have ne' := p.pathNe r (r+2) (by omega) (by omega) (by omega)
  have m : f r ∈ G.nbr L (f (r+1)) := mem_filter.mpr ⟨a.first,G.symm a.edge⟩
  have n : f (r+2) ∈ G.nbr L (f (r+1)) := mem_filter.mpr ⟨b.second,b.edge⟩
  refine ⟨?_,u,mem_filter.mpr ⟨a.outer,G.symm a.two⟩,v,mem_filter.mpr ⟨b.outer,G.symm b.one⟩,
    a.flipped.different b ne',⟨_,mem_inter.mpr ⟨m,mem_filter.mpr ⟨a.first,a.one⟩⟩⟩,
    ⟨_,mem_inter.mpr ⟨n,mem_filter.mpr ⟨b.second,b.two⟩⟩⟩⟩
  simpa [ne'] using card_le_card (insert_subset m (singleton_subset_iff.mpr n))

end PathSix
end A404254Lean.Graph
