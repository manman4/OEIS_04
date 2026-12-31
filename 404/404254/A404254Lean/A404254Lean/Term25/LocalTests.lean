import A404254Lean.Term25.Growth
import A404254Lean.Term25.Fourteen
import A404254Lean.Center

/-! Equivalence of the insertion tests, including edges in either order. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s : Vertices} {v : ℕ}

def OldEdges (G : Graph) (s : Vertices) (v : ℕ) :=
  ∀ x ∈ s, ∀ y ∈ G.nbr s x, G.adj v x → G.adj v y → G.nbr (G.nbr s x) y = ∅

theorem one_test (h : AtMostOne G s) (o : v ∉ s) :
    AtMostOne G (insert v s) ↔ Cap G (G.nbr s v) 1 ∧ OldEdges G s v := by
  constructor
  · intro a
    refine ⟨(new_edge_test ..).mp (a v (mem_insert_self ..)),?_⟩
    intro x m y p
    exact (old_edge_test o m p h).mp
      (a x (mem_insert_of_mem m) y (filter_subset_filter _ (subset_insert ..) p))
  rintro ⟨a,b⟩ x m y p
  rcases mem_insert.mp m with rfl|mx
  · exact (new_edge_test ..).mpr a _ p
  obtain ⟨my,e⟩ := mem_filter.mp p
  rcases mem_insert.mp my with rfl|my
  · rw [common_nbr,inter_comm,← common_nbr]
    exact (new_edge_test ..).mpr a x (mem_filter.mpr ⟨m,G.symm e⟩)
  exact (old_edge_test o mx (mem_filter.mpr ⟨my,e⟩) h).mpr
    (b _ mx _ (mem_filter.mpr ⟨my,e⟩))

theorem cap_top (p : Top G (insert v s) v) :
    Cap G (insert v s) 7 ↔ (G.nbr s v).card ≤ 7 := by
  have e := self_nbr G s v
  exact ⟨fun h => e ▸ h v (mem_insert_self ..),fun h i m =>
    (p i m).trans ((congrArg Finset.card e).le.trans h)⟩

theorem grow_family (h : Family G s) (o : v ∉ s) (p : Top G (insert v s) v) :
    Family G (insert v s) ↔
      (G.nbr s v).card ≤ 7 ∧ Cap G (G.nbr s v) 1 ∧ OldEdges G s v ∧
      G.compl.free (s \ G.nbr s v) 4 := by
  have a := new_indep_test o h.alpha
  have b := one_test h.one o
  have c := cap_top p
  exact ⟨fun z => ⟨c.mp z.cap,(b.mp z.one).1,(b.mp z.one).2,a.mp z.alpha⟩,
    fun z => ⟨a.mpr z.2.2.2,b.mpr ⟨z.2.1,z.2.2.1⟩,c.mpr z.1⟩⟩

theorem grow_R (h : RFamily G s) (o : v ∉ s) (p : Top G (insert v s) v) :
    RFamily G (insert v s) ↔
      (G.nbr s v).card ≤ 7 ∧ ¬G.tri (G.nbr s v) ∧ ¬G.compl.tri (s \ G.nbr s v) := by
  have f : G.free (insert v s) 4 ↔ ¬G.tri (G.nbr s v) := by
    rw [free_insert_iff,free_three_iff,and_iff_right h.free]
  have a := alpha_insert_iff (G:=G) o
  rw [and_iff_right h.alpha] at a
  exact ⟨fun z => ⟨(cap_top p).mp z.cap,f.mp z.free,a.mp z.alpha⟩,
    fun z => ⟨f.mpr z.2.1,a.mpr z.2.2,(cap_top p).mpr z.1⟩⟩

end A404254Lean.Term25
