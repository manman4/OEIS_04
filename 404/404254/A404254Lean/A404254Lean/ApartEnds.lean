import A404254Lean.LinkEnds

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}

namespace Leaves
variable (p : G.Leaves L i j)
include p

theorem endsApart (m : t ∈ L) (it : G.adj i t) (jt : G.adj j t) : False := by
  have a := (eq_of_subset_of_card_le (singleton_subset_iff.mpr
    (show t ∈ G.nbr L i from mem_filter.mpr ⟨m,it⟩)) (by simp [p.da])).symm
  have b := (eq_of_subset_of_card_le (singleton_subset_iff.mpr
    (show t ∈ G.nbr L j from mem_filter.mpr ⟨m,jt⟩)) (by simp [p.db])).symm
  have c : G.nbr L t = {i,j} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,nbr,p.a,p.b,G.symm it,G.symm jt]
    rw [p.reg t m (ne it).symm (ne jt).symm]
    simp [p.diff]
  have h := card_sdiff_of_subset (insert_subset p.a (insert_subset p.b
    (singleton_subset_iff.mpr m)))
  rw [triple_card p.diff (ne it) (ne jt),p.six] at h
  have q := p.regularRest (U := {i,j,t}) (by simp) (by simp) (by omega) (by
    intro v n
    simp only [mem_insert,mem_singleton] at n
    rcases n with rfl|rfl|rfl <;> simp [a,b,c,insert_subset_iff])
  obtain ⟨f,d⟩ := q.cycle_order (by decide : 1 ≤ 2) h
  exact q.thin ⟨f 0,d.mem 0 (by decide),f 1,d.mem 1 (by decide),f 2,d.mem 2 (by decide),
    (d.adj 0 (by decide) 1 (by decide)).mpr (by decide),
    (d.adj 0 (by decide) 2 (by decide)).mpr (by decide),
    (d.adj 1 (by decide) 2 (by decide)).mpr (by decide)⟩

end Leaves
end A404254Lean.Graph
