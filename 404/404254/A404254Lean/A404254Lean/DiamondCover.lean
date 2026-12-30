import A404254Lean.MissedPair

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
variable {f : ℕ → ℕ}

variable {H : Graph} {V A B : Vertices}

def UnderEdge (H : Graph) (s A : Vertices) : Prop :=
  ∃ u ∈ s, ∃ v ∈ s, H.adj u v ∧ A ⊆ H.diamond s u v

def PolePair (f : ℕ → ℕ) (A : Vertices) : Prop :=
  ∃ i ∈ base, A = {f i,f (opposite i)}

theorem Reduced.cliqueCover (g : H.Reduced s) (m : A ⊆ s) (c : H.clique A) :
    H.UnderEdge s A := by
  have pick : ∃ u ∈ s, A.Nonempty → u ∈ A := by
    by_cases h : A.Nonempty
    · obtain ⟨u,p'⟩ := h
      exact ⟨u,m p',fun _ => p'⟩
    obtain ⟨u,l⟩ := card_pos.mp (show 0 < s.card by rw [g.size]; decide)
    exact ⟨u,l,fun q' => False.elim (h q')⟩
  obtain ⟨u,l,a'⟩ := pick
  by_cases small : A ⊆ {u}
  · obtain ⟨v,n⟩ := card_pos.mp (show 0 < (H.nbr s u).card by rw [g.regFive l]; decide)
    obtain ⟨vs,e⟩ := mem_filter.mp n
    exact ⟨_,l,_,vs,e,Subset.trans small (singleton_subset_iff.mpr (mem_insert_self ..))⟩
  obtain ⟨v,n,no⟩ := not_subset.mp small
  have u' := a' ⟨v,n⟩
  have e := c n u' (fun eq => no (mem_singleton.mpr eq))
  refine ⟨v,m n,u,l,e,?_⟩
  intro t h
  rw [diamond,mem_insert,mem_insert]
  by_cases d : t = v
  · exact .inl d
  by_cases r : t = u
  · exact .inr (.inl r)
  exact .inr (.inr (mem_inter.mpr ⟨mem_filter.mpr ⟨m h,c n h (Ne.symm d)⟩,
    mem_filter.mpr ⟨m h,c u' h (Ne.symm r)⟩⟩))

theorem commonCover (m : u ∈ s) (n : v ∈ s)
    (e : (H.nbr s u ∩ H.nbr s v).card = 2) (c : H.clique (H.nbr s u ∩ H.nbr s v))
    (sub : ∀ t ∈ A, t ≠ u → t ≠ v → t ∈ H.nbr s u ∩ H.nbr s v) :
    H.UnderEdge s A := by
  obtain ⟨i,j,d,q'⟩ := card_eq_two.mp e
  have i' : i ∈ H.nbr s u ∩ H.nbr s v := by simp [q']
  have j' : j ∈ H.nbr s u ∩ H.nbr s v := by simp [q']
  obtain ⟨im,in'⟩ := mem_inter.mp i'
  obtain ⟨jm,jn⟩ := mem_inter.mp j'
  refine ⟨i,(mem_filter.mp im).1,j,(mem_filter.mp jm).1,c i' j' d,?_⟩
  intro t h
  rw [diamond,mem_insert,mem_insert]
  by_cases a' : t = u
  · subst t
    exact .inr (.inr (mem_inter.mpr ⟨mem_filter.mpr ⟨m,H.symm (mem_filter.mp im).2⟩,
      mem_filter.mpr ⟨m,H.symm (mem_filter.mp jm).2⟩⟩))
  by_cases b' : t = v
  · subst t
    exact .inr (.inr (mem_inter.mpr ⟨mem_filter.mpr ⟨n,H.symm (mem_filter.mp in').2⟩,
      mem_filter.mpr ⟨n,H.symm (mem_filter.mp jn).2⟩⟩))
  have l := sub t h a' b'
  rw [q',mem_insert,mem_singleton] at l
  exact l.imp_right Or.inl

end A404254Lean.Graph
