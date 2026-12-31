import A404254Lean.Term25.SideRun

namespace A404254Lean.Term25
open Finset Graph
open scoped Classical

variable {G : Graph} {H : Vertices} {c : Catalogues}

def SideInput (S : Class) (G : Graph) (A B : Vertices) :=
  ∃ F T f g, ∃ (rows : ℕ → Vertices),
    Relabel G F A f ∧ S F (A.image f) ∧ Relabel G.compl T B g ∧ S T (B.image g) ∧
    (∀ j ∈ B, rows (g j) ⊆ A.image f ∧ ∀ i ∈ A, f i ∈ rows (g j) ↔ G.adj i j) ∧
    (∀ i ∈ B, ∀ j ∈ B, T.compl.adj (g i) (g j) ↔ G.adj i j)

def SplitLeaf (S : Class) (G : Graph) (H : Vertices) :=
  H.card = 14 ∧ ∃ v ∈ H, SideInput S G (G.nbr H v) (G.miss H v) ∧
    (SideRun G H v 5 (G.nbr H v).card ∨ SideRun G H v (G.nbr H v).card 7)

def RestoreLeaf (R : Class) (G : Graph) (H : Vertices) :=
  H.card = 14 ∧ ∃ I, Four G H I ∧ Represented R G (H \ I) ∧ G.hits (H \ I) 8 ∧
    (∀ key, ∃ xs : List ℕ, xs.length = 4 ∧
      Walk key (fun Q i => ∀ A ⊆ insert i (I \ Q), ∀ B ⊆ H \ I,
        A.card + B.card = 8 → ¬G.tri B → strikes G A B) 0 I xs) ∧
    (∀ i ∈ I, ¬G.tri (G.nbr (H \ I) i) ∧ (G.nbr (H \ I) i).card ≤ 7) ∧
    (∀ z ∈ H \ I, (G.nbr (H \ I) z).card + (G.nbr I z).card ≤ 7) ∧
    (∀ A ⊆ I, A.card = 3 → ∀ x ∈ H \ I, ∃ z ∈ A, G.adj z x) ∧ SeesTwo G H

/-- External boundary: seed generation, canonicalization of completed runs
and finite code lists. Repeated occurrences of a canonical code are harmless. -/
structure CatalogOutput (c : Catalogues) (S R : Class)
    (norm : Graph → Vertices → Graph × Vertices) : Prop where
  seeds : ∀ (T : Graph) (B : Vertices), 5 ≤ B.card → B.card ≤ 8 → ¬T.tri B → T.alphaLE B 3 → Represented S T B
  grow : Steps RFamily R 10
  sound : ∀ (G : Graph) (H : Vertices), H.card = 14 → Entry G H (norm G H)
  codesA : {t | ∃ G H, SplitLeaf S G H ∧ norm G H = t} ⊆ Set.range c.first
  codesB : {t | ∃ G H, RestoreLeaf R G H ∧ norm G H = t} ⊆ Set.range c.second
  masksA : ∀ i, NoMask (c.first i).1 (c.first i).2
  masksB : ∀ i, NoMask (c.second i).1 (c.second i).2

variable {S R : Class} {norm : Graph → Vertices → Graph × Vertices}

theorem CatalogOutput.complete (o : CatalogOutput c S R norm) : CatalogChecks c := by
  refine ⟨?_,?_,o.masksA,o.masksB⟩
  · intro T U n h a v m done
    obtain ⟨⟨i,j⟩,⟨k,l⟩,⟨p,q⟩,⟨r,s⟩⟩ := h.sides a n m
    obtain ⟨F,f,u,b⟩ := o.seeds _ _ p (by omega) i j
    obtain ⟨L,g,w,d⟩ := o.seeds _ _ (by omega : 5 ≤ (T.miss U v).card) s k l
    obtain ⟨rows,z⟩ := between_sides u w
    have leaf : SplitLeaf S T U := ⟨n,v,m,⟨F,L,f,g,rows,u,b,w,d,z⟩,
      done.imp (fun t => side_run h a n m t.1) (fun t => side_run h a n m t.1)⟩
    obtain ⟨x,e⟩ := o.codesA (show ∃ G H, SplitLeaf S G H ∧ norm G H = norm T U from ⟨T,U,leaf,rfl⟩)
    exact ⟨x,by rw [e]; exact o.sound T U n⟩
  intro T U n h a I f r b
  have k := (h.rest n f).1
  have leaf : RestoreLeaf R T U := ⟨n,I,f,r_cover o.grow r (by omega) k.le,b,
    fun key => (four_suffix h f key).1,(four_suffix h f id).2.1,(four_suffix h f id).2.2,
    fun _ p j _ m => a.covers f p j m,a⟩
  obtain ⟨x,e⟩ := o.codesB (show ∃ G H, RestoreLeaf R G H ∧ norm G H = norm T U from ⟨T,U,leaf,rfl⟩)
  exact ⟨x,by rw [e]; exact o.sound T U n⟩

end A404254Lean.Term25
