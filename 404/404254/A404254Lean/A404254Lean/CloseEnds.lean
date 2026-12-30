import A404254Lean.ApartEnds

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}

namespace Leaves

def close (p : G.Leaves L i j) : Graph where
  adj t u := G.adj t u ∨ (t = i ∧ u = j) ∨ (t = j ∧ u = i)
  symm := by
    rintro _ _ (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact .inl (G.symm e)
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inr (.inl ⟨rfl,rfl⟩)
  loop t := by
    rintro (e|⟨h,k⟩|⟨h,k⟩)
    · exact G.loop _ e
    · exact p.diff (h.symm.trans k)
    · exact p.diff (k.symm.trans h)

variable (p : G.Leaves L i j)
include p

theorem closeThin : ¬p.close.tri L := by
  have no : ∀ {t}, t ∈ L → p.close.adj i t → p.close.adj j t → False := by
    intro t m r q
    have it := ne r
    have jt := ne q
    have u : G.adj i t := by simpa [close,p.diff,jt.symm] using r
    have v : G.adj j t := by simpa [close,p.diff.symm,it.symm] using q
    exact p.endsApart m u v
  have orig : ∀ {a b c}, c ∈ L → p.close.adj a b → p.close.adj a c →
      p.close.adj b c → G.adj a b := by
    rintro a b c m (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩) e f
    · exact h
    · exact False.elim (no m e f)
    · exact False.elim (no m f e)
  rintro ⟨a,m,b,n,c,h,r,q,d⟩
  exact p.nt ⟨a,m,b,n,c,h,orig h r q d,orig n q r (p.close.symm d),
    orig m d (p.close.symm r) (p.close.symm q)⟩

theorem closeRegular (e : ¬G.adj i j) : p.close.SmallRegular L := by
  refine ⟨by rw [p.six]; decide,?_,p.closeThin⟩
  intro t m
  by_cases h : t = i
  · subst t
    have q : p.close.nbr L i = insert j (G.nbr L i) := by
      ext u
      simp [nbr,close,p.diff]
      by_cases d : u = j
      · simp [d,p.b]
      simp [d]
    rw [q,card_insert_of_notMem (show j ∉ G.nbr L i by simp [nbr,e]),p.da]
  by_cases k : t = j
  · subst t
    have q : p.close.nbr L j = insert i (G.nbr L j) := by
      ext u
      simp [nbr,close,p.diff.symm]
      by_cases d : u = i
      · simp [d,p.a]
      simp [d]
    have off : ¬G.adj j i := fun o => e (G.symm o)
    rw [q,card_insert_of_notMem (show i ∉ G.nbr L j by simp [nbr,off]),p.db]
  have q : p.close.nbr L t = G.nbr L t := by ext u; simp [nbr,close,h,k]
  rw [q,p.reg _ m h k]

end Leaves
end A404254Lean.Graph
