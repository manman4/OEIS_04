import A404254Lean.Core

/-! The union of the three common neighbourhoods contains the support
of every triangle and has cardinality at most twelve. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {T G : Graph} {s u : Vertices} {a b c x v : ℕ}

theorem common_indep (f : T.free s 4) (ha : a ∈ s) (hb : b ∈ s) (e : T.adj a b) :
    T.indep (T.nbr s a ∩ T.nbr s b) := by
  have t := free_three_iff.mp (nbr_free ha f)
  have h := indep_nbr t (show b ∈ T.nbr s a from mem_filter.mpr ⟨hb,e⟩)
  exact indep_sub (fun _ m => mem_filter.mpr ⟨(mem_inter.mp m).1,
    (mem_filter.mp (mem_inter.mp m).2).2⟩) h

noncomputable def support (T : Graph) (s : Vertices) (a b c : ℕ) :=
  (T.nbr s a ∩ T.nbr s b) ∪ (T.nbr s a ∩ T.nbr s c) ∪ (T.nbr s b ∩ T.nbr s c)

theorem core.labels (q : T.core s a b c) :
    a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ T.adj a b ∧ T.adj a c ∧ T.adj b c := by
  have ca := q.1.2.1
  have ab : a ≠ b := by rintro rfl; by_cases e : a = c <;> simp [e] at ca
  have ac : a ≠ c := by rintro rfl; simp [ab,ab.symm] at ca
  have bc : b ≠ c := by rintro rfl; simp [ab] at ca
  exact ⟨q.1.1 (by simp),q.1.1 (by simp),q.1.1 (by simp),
    q.1.2.2 (by simp) (by simp) ab,q.1.2.2 (by simp) (by simp) ac,
    q.1.2.2 (by simp) (by simp) bc⟩

theorem support_bound (f : T.free s 4) (d : T.alphaLE s 4) (q : T.core s a b c) :
    (T.support s a b c).card ≤ 12 := by
  obtain ⟨ha,hb,hc,ab,ac,bc⟩ := q.labels
  have bound {x y} (i : x ∈ s) (j : y ∈ s) (e : T.adj x y) :
      (T.nbr s x ∩ T.nbr s y).card ≤ 4 :=
    d _ (Subset.trans inter_subset_left (nbr_subset ..)) (common_indep f i j e)
  unfold support
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (bound ha hb ab) (bound ha hc ac))) (bound hb hc bc))

theorem support_contains (q : T.core s a b c) (i : T.block s u) :
    u ⊆ T.support s a b c := by
  obtain ⟨ha,hb,hc,ab,ac,bc⟩ := q.labels
  intro x hx
  have sx := i.1 hx
  have f := i.2.2
  have g := q.2 u i
  simp only [support,mem_union,mem_inter,nbr,mem_filter,sx,true_and]
  by_cases ax : a = x
  · subst x; exact Or.inr ⟨T.symm ab,T.symm ac⟩
  by_cases bx : b = x
  · subst x; exact Or.inl (Or.inr ⟨ab,T.symm bc⟩)
  by_cases cx : c = x
  · subst x; exact Or.inl (Or.inl ⟨ac,bc⟩)
  rcases g with ⟨p,r⟩|⟨p,r⟩|⟨p,r⟩
  · exact Or.inl (Or.inl ⟨f p hx ax,f r hx bx⟩)
  · exact Or.inl (Or.inr ⟨f p hx ax,f r hx cx⟩)
  · exact Or.inr ⟨f p hx bx,f r hx cx⟩

theorem triple_block (hx : x ∈ s) (ha : a ∈ s) (hb : b ∈ s)
    (xa : T.adj x a) (xb : T.adj x b) (ab : T.adj a b) : T.block s {x,a,b} := by
  refine ⟨by simp [insert_subset_iff,hx,ha,hb],triple_card (ne xa) (ne xb) (ne ab),?_⟩
  intro i hi j hj n
  simp only [mem_insert,mem_singleton] at hi hj
  have := T.symm xa
  have := T.symm xb
  have := T.symm ab
  grind

theorem off_support (q : T.core s a b c) (hv : v ∈ s) (o : v ∉ T.support s a b c) :
    T.indep (T.nbr s v) := by
  intro x hx y hy e
  obtain ⟨sx,vx⟩ := mem_filter.mp hx
  obtain ⟨sy,vy⟩ := mem_filter.mp hy
  exact o (support_contains q (triple_block hv sx sy vx vy e) (by simp))

theorem off_exists (q : T.core s a b c) (n : s.card = 14) (f : T.free s 4)
    (d : T.alphaLE s 4) : ∃ v ∈ s, T.indep (T.nbr s v) := by
  have e := support_bound f d q
  by_contra! r
  have sb : s ⊆ T.support s a b c := by
    intro x hx
    by_contra o
    exact r x hx (off_support q hx o)
  have := card_le_card sb
  omega

end A404254Lean.Graph
