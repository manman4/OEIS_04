import A404254Lean.StrandColor
import A404254Lean.OddLength

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G T : Graph} {s V W A B : Vertices} {a b x y z : ℕ}

theorem strandPiece (m : V.Nonempty) (deg : ∀ i ∈ V, (T.nbr V i).card ≤ 2) :
    ∃ W ⊆ V, ∃ a b, T.Strand W a b ∧
      ∀ x ∈ W, ∀ y ∈ V \ W, ¬T.adj x y := by
  let K := V.powerset.filter fun s => ∃ i j, T.Strand s i j
  obtain ⟨l,ml⟩ := m
  have s' : {l} ∈ K := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ml),
    l,l,.single l⟩
  obtain ⟨U,mU,top⟩ := exists_max_image K Finset.card ⟨_,s'⟩
  obtain ⟨su,i,j,p⟩ := mem_filter.mp mU
  have sub := mem_powerset.mp su
  refine ⟨U,sub,i,j,p,?_⟩
  intro w mw r mr e
  obtain ⟨vr,o⟩ := mem_sdiff.mp mr
  have hi : insert r U ∈ K := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset vr sub),?_⟩
    rcases p.strandSaturated sub deg mw vr o e with d|d
    · subst w
      exact ⟨r,j,.step o (T.symm e) p⟩
    · subst w
      exact ⟨r,i,.step o (T.symm e) p.backwards⟩
  have b' := top _ hi
  rw [card_insert_of_notMem o] at b'
  omega

theorem colorPiece (p : G.compl.Strand W a b) (sub : W ⊆ V)
    (deg : ∀ i ∈ V, (G.compl.nbr V i).card ≤ 2)
    (t : ¬G.compl.tri V) (h : G.hits V 5) :
    ∃ A B : Vertices, A ∪ B ⊆ W ∧ G.compl.indep A ∧ G.compl.indep B ∧
      (A ∪ B = W ∨ (7 ≤ W.card ∧ (A ∪ B).card + 1 = W.card)) := by
  by_cases e : W.card % 2 = 0 ∨ ¬G.compl.adj a b
  · obtain ⟨L,R,r,l,s'⟩ := p.closedPath sub deg e
    exact ⟨L,R,by rw [r],l,s',.inl r⟩
  push Not at e
  have d := p.oddLength sub t h e.2 e.1
  obtain ⟨U,m,i,f,q,c,o⟩ := p.unstep (by omega)
  obtain ⟨L,R,r,l,s',_⟩ := q.openColor (Subset.trans m sub) deg (sub p.tips.1) o (G.compl.symm f)
  exact ⟨L,R,by rw [r]; exact m,l,s',.inr ⟨d,by rw [r,c]⟩⟩

end A404254Lean.Graph
