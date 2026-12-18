import A403799Lean.Alternating
import A403799Lean.Steiner

/-! Point links for a rooted STS(15). Use the added point and any
old point as the two distinguished points. -/
namespace A403799
open Finset

theorem mate_of_unique {X : Type} [DecidableEq X] (S : Finset X) (R : X → X → Prop)
    (sym : ∀ x y, R x y → R y x) (ne : ∀ x y, R x y → y ≠ x)
    (one : ∀ x ∈ S, ∃! y, y ∈ S ∧ R x y) :
    ∃ a, MatchingOn S a ∧ ∀ x ∈ S, R x (a x) := by
  classical
  have ex : ∀ x, ∃ y, x ∈ S → y ∈ S ∧ R x y := by
    intro x
    by_cases h : x ∈ S
    · obtain ⟨y,p,_⟩ := one x h; exact ⟨y,fun _ => p⟩
    · exact ⟨x,fun hx => (h hx).elim⟩
  choose a ha using ex
  refine ⟨a,⟨fun x h => (ha x h).1,?_,fun x h => ne _ _ (ha x h).2⟩,fun x h => (ha x h).2⟩
  intro x hx
  obtain ⟨hy,h⟩ := ha x hx
  exact (one _ hy).unique (ha _ hy) ⟨hx,sym _ _ h⟩

abbrev V14 := Fin 14

lemma root_mates {P M} (h : Rooted P M) :
    ∃ a, MatchingOn univ a ∧ ∀ x : V14, ({x,a x} : Finset V14) ∈ M := by
  have two : ∀ e ∈ M, e.card = 2 := by
    intro e he
    rw [h.2.2.1] at he
    exact (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  have one : ∀ x ∈ (univ : Finset V14), ∃! y, y ∈ (univ : Finset V14) ∧
      ({x,y} : Finset V14) ∈ M := by
    intro x _
    obtain ⟨e,he⟩ := card_eq_one.mp (h.2.2.2 x)
    have hit := mem_filter.mp (show e ∈ M.filter (x ∈ ·) by rw [he]; simp)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (star_mem.mpr ⟨hit.2,two _ hit.1⟩)
    refine ⟨y,⟨mem_univ _,hit.1⟩,?_⟩
    intro z hz
    have eq := mem_singleton.mp (he ▸ (show ({x,z} : Finset V14) ∈ M.filter (x ∈ ·)
      from mem_filter.mpr ⟨hz.2,by simp⟩))
    have hy' : y ∈ ({x,z} : Finset V14) := by rw [eq]; simp
    exact (Or.resolve_left (by simpa using hy' : y = x ∨ y = z) (mem_erase.mp hy).1).symm
  obtain ⟨a,ha,b⟩ := mate_of_unique univ (fun x y : V14 => ({x,y} : Finset V14) ∈ M)
    (by intro x y e; rwa [pair_comm]) (by
      intro x y e eq; subst y; have := two _ e; simp at this) one
  exact ⟨a,ha,fun x => b x (mem_univ _)⟩

def Link (P : Finset (PairSet 14)) (v x y : V14) : Prop :=
  y ≠ x ∧ ∃ p ∈ P, support p = {v,x,y}

def LinkTypes (P : Finset (PairSet 14)) (M : PairSet 14) :=
  ∀ v : V14, ∃ w : V14, ({v,w} : Finset V14) ∈ M ∧
    ∃ a b : V14 → V14, ∃ L, let S := (univ : Finset V14) \ {v,w}
      MatchingOn S a ∧ MatchingOn S b ∧
      (∀ x ∈ S, ({x,a x} : Finset V14) ∈ M ∧ Link P v x (b x)) ∧
      Rings a b S L ∧ FourShapes L

set_option maxHeartbeats 650000 in
theorem link_types {P M} (h : Rooted P M) : LinkTypes P M := by
  obtain ⟨a,ha,edge⟩ := root_mates h
  have apart : ∀ p ∈ P, ∀ e ∈ M, ¬ e ⊆ support p := by
    intro p hp e he sub
    rw [h.2.2.1] at he
    exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨p,hp,
      mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp (mem_sdiff.mp he).1).2⟩⟩)
  intro v
  let S := (univ : Finset V14) \ {v,a v}
  have av := ha.ne v (mem_univ _)
  have sz : S.card = 12 := by simp [S,card_sdiff_of_subset,av.symm]
  have ma : MatchingOn S a := ha.remove (by
    intro x hx; simp at hx; rcases hx with h'|h'
    · simp [h']
    · simp [h',ha.inv v (mem_univ _)])
  have rel : ∀ x ∈ S, ∃! y, y ∈ S ∧ Link P v x y := by
    intro x hx
    have t : x ≠ v ∧ x ≠ a v := by simpa [S] using hx
    have nm : ({v,x} : Finset V14) ∉ M := by
      intro e
      obtain ⟨z,hz⟩ := card_eq_one.mp (h.2.2.2 v)
      have eq : ({v,x} : Finset V14) = {v,a v} := by
        have eq' : ∀ u : V14, ({v,u} : Finset V14) ∈ M → ({v,u} : Finset V14) = z :=
          fun u hu => mem_singleton.mp (hz ▸ (show ({v,u} : Finset V14) ∈ M.filter (v ∈ ·)
            from mem_filter.mpr ⟨hu,by simp⟩))
        exact (eq' _ e).trans (eq' _ (edge v)).symm
      have : x ∈ ({v,a v} : Finset V14) := by rw [← eq]; simp
      simp [t.1,t.2] at this
    have cov : ({v,x} : Finset V14) ∈ P.biUnion triEdges := by
      by_contra nc
      apply nm; rw [h.2.2.1]
      exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [t.1.symm]⟩,nc⟩
    obtain ⟨p,hp,ep⟩ := mem_biUnion.mp cov
    have sub := (mem_powersetCard.mp ep).1
    have card := card_sdiff_add_card_eq_card sub
    rw [h.1 p hp,(mem_powersetCard.mp ep).2] at card
    obtain ⟨y,hy⟩ := card_eq_one.mp (show (support p \ {v,x}).card = 1 by omega)
    have my := mem_sdiff.mp (show y ∈ support p \ {v,x} by rw [hy]; simp)
    have ny : y ≠ v ∧ y ≠ x := by simpa using my.2
    have eq : support p = {v,x,y} := by
      have e := union_sdiff_of_subset sub
      rw [hy] at e
      exact e.symm.trans (by ext z; simp; tauto)
    have ys : y ∈ S := by
      have ya : y ≠ a v := by
        intro ey
        apply apart _ hp _ (edge v)
        rw [eq,ey]; simp
      simp [S,ny.1,ya]
    refine ⟨y,⟨ys,ny.2,p,hp,eq⟩,?_⟩
    rintro z ⟨zs,zx,q,hq,eq'⟩
    have ez : ({v,x} : Finset V14) ∈ triEdges q := by
      apply mem_powersetCard.mpr
      rw [eq']; simp [t.1.symm]
    have same : p = q := by
      by_contra ne; exact disjoint_left.mp (h.2.1 hp hq ne) ep ez
    subst q
    have : z ∈ support p \ {v,x} := by
      have zv : z ≠ v := fun e => (mem_sdiff.mp zs).2 (by simp [e])
      rw [eq']; simp [zv,zx]
    rwa [hy,mem_singleton] at this
  obtain ⟨b,mb,links⟩ := mate_of_unique S (Link P v) (by
    rintro x y ⟨ne,p,hp,e⟩; exact ⟨ne.symm,p,hp,by rw [e,pair_comm x y]⟩)
    (fun _ _ u => u.1) rel
  have diff : ∀ x ∈ S, a x ≠ b x := by
    intro x hx e
    obtain ⟨_,p,hp,eq⟩ := links x hx
    apply apart _ hp _ (edge x)
    rw [eq,e]; simp
  obtain ⟨L,r,s,d⟩ := alternating_cycles ma mb diff
  exact ⟨a v,edge v,a,b,L,ma,mb,fun x hx => ⟨edge x,links x hx⟩,
    r,(cycle_shapes L d).1 (s.trans sz)⟩
end A403799
