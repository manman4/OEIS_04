import A403799Lean.TrianglePacking

/-! Component partitions for the two searches. The same two-edge
component is represented by its two arms, an isolated edge by a singleton. -/
namespace A403799
open Finset
variable {n k : ℕ} {c : Coloring n k}

def Alone (c : Coloring n k) (e : Finset (Fin n)) : Prop :=
  e.card = 2 ∧ ∀ a ∈ edges univ, c a = c e → (e ∩ a).Nonempty → e = a

lemma alone_base (hn : 4 ≤ n) (hc : Valid c) {v p} (hp : p ∈ centered c v) :
    Alone c (base v p) := by
  obtain ⟨ne,h⟩ := base_facts c hp
  have a : base v p ∈ triEdges p := by rw [h]; simp
  obtain ⟨sub,h2⟩ := mem_powersetCard.mp a
  refine ⟨h2,?_⟩
  intro b hb eq hit
  by_contra hne
  obtain ⟨x,hx⟩ := hit
  obtain ⟨x1,x2⟩ := mem_inter.mp hx
  exact base_isolated hn hc (center_cherry hp) a ne (mem_powersetCard.mp hb).2
    ⟨x,mem_inter.mpr ⟨sub x1,x2⟩⟩ hne eq.symm

lemma alone_outside {e} (he : e ∈ outside c) : Alone c e := by
  obtain ⟨a,h⟩ := mem_sdiff.mp he
  have h2 := (mem_powersetCard.mp a).2
  refine ⟨h2,?_⟩
  intro b hb eq hit
  by_contra ne
  obtain ⟨v,hv⟩ := hit
  obtain ⟨h1,h3⟩ := mem_inter.mp hv
  have ea := star_mem.mpr ⟨h1,h2⟩
  have eb := star_mem.mpr ⟨h3,(mem_powersetCard.mp hb).2⟩
  have hp : ({e,b} : PairSet n) ∈ centered c v := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,by simp [ne]⟩,by simp [eq]⟩
    intro z hz; simp at hz; rcases hz with rfl|rfl <;> assumption
  exact h (mem_biUnion.mpr ⟨{e,b},mem_biUnion.mpr ⟨v,mem_univ _,hp⟩,
    by rw [(base_facts c hp).2]; simp⟩)

lemma arms_incident {i p} (hp : p ∈ armSet c i) {x} (hx : x ∈ support p) :
    ∃ e ∈ p, x ∈ e ∧ e.card = 2 ∧ c e = i := by
  obtain ⟨v,_,h⟩ := mem_biUnion.mp (arm_mem c hp).1
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
  exact ⟨e,he,hx,(star_mem.mp ((mem_powersetCard.mp (mem_filter.mp h).1).1 he)).2,
    (arm_mem c hp).2 _ he⟩

lemma absent_disjoint {v i} (h : deg c v i = 0) {e : Finset (Fin n)}
    (h2 : e.card = 2) (col : c e = i) : v ∉ e := by
  intro a
  have he : e ∈ localEdges c v i := mem_filter.mpr ⟨star_mem.mpr ⟨a,h2⟩,col⟩
  exact notMem_empty e (by rwa [← (card_eq_zero.mp (show (localEdges c v i).card = 0 from h))])

lemma alone_disjoint {i p e} (hp : p ∈ armSet c i) (he : Alone c e)
    (col : c e = i) : Disjoint (support p) e := by
  apply disjoint_left.mpr
  intro x hx hex
  obtain ⟨a,ha,hx',h2,hcol⟩ := arms_incident hp hx
  have eq := he.2 a (mem_powersetCard.mpr ⟨subset_univ _,h2⟩)
    (hcol.trans col.symm) ⟨x,mem_inter.mpr ⟨hex,hx'⟩⟩
  subst a
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp (arm_mem c hp).1
  obtain ⟨hs,hp2⟩ := mem_powersetCard.mp (mem_filter.mp hv).1
  have pos : 0 < (p.erase e).card := by rw [card_erase_of_mem ha,hp2]; decide
  obtain ⟨b,hb⟩ := card_pos.mp pos
  obtain ⟨ne,hb⟩ := mem_erase.mp hb
  obtain ⟨hvb,hb2⟩ := star_mem.mp (hs hb)
  exact ne.symm (he.2 b (mem_powersetCard.mpr ⟨subset_univ _,hb2⟩)
    (((arm_mem c hp).2 b hb).trans col.symm)
    ⟨v,mem_inter.mpr ⟨(star_mem.mp (hs ha)).1,hvb⟩⟩)

lemma outside_not_base {v p e} (hp : p ∈ centered c v) (he : e ∈ outside c) :
    e ≠ base v p := by
  intro eq; subst e
  exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨p,mem_biUnion.mpr ⟨v,mem_univ _,hp⟩,
    by rw [(base_facts c hp).2]; simp⟩)

lemma base_inj (hn : 4 ≤ n) (hc : Valid c) {v w p q}
    (hp : p ∈ centered c v) (hq : q ∈ centered c w) (eq : base v p = base w q) :
    p = q ∧ v = w := by
  have a : base v p ∈ triEdges p := by rw [(base_facts c hp).2]; simp
  have b : base v p ∈ triEdges q := by rw [eq,(base_facts c hq).2]; simp
  have h : p = q := by
    by_contra ne
    exact disjoint_left.mp (triangle_disjoint c hn hc
      (mem_biUnion.mpr ⟨v,mem_univ _,hp⟩) (mem_biUnion.mpr ⟨w,mem_univ _,hq⟩) ne) a b
  subst q
  refine ⟨rfl,?_⟩
  by_contra ne
  exact disjoint_left.mp (center_disjoint c (mem_univ v) (mem_univ w) ne) hp hq

/-- Every vertex in a colour is either missing, in an arm triangle,
in an outside edge, or in the base opposite a missing point. -/
theorem component_cover (hn : 4 ≤ n) (hc : Valid c) (i : Fin k) (v : Fin n) :
    deg c v i = 0 ∨ (∃ p ∈ armSet c i, v ∈ support p) ∨
    (∃ e ∈ outside c, c e = i ∧ v ∈ e) ∨
    ∃ w, ∃ p ∈ centered c w, c (base w p) = i ∧ v ∈ base w p := by
  by_cases h : deg c v i = 0
  · exact Or.inl h
  obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨he,eq⟩ := mem_filter.mp he
  obtain ⟨hv,h2⟩ := star_mem.mp he
  by_cases a : e ∈ covered c
  · obtain ⟨p,hp,h'⟩ := mem_biUnion.mp a
    obtain ⟨j,hj⟩ := arm_exists c hn hc hp
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hp
    have hs := (mem_powersetCard.mp h').1 hv
    rw [(base_facts c hw).2] at h'
    rcases mem_insert.mp h' with rfl|h'
    · exact Or.inr (Or.inr (Or.inr ⟨w,p,hw,eq,hv⟩))
    · have eij := ((arm_mem c hj).2 e h').symm.trans eq
      exact Or.inr (Or.inl ⟨p,eij ▸ hj,hs⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e,mem_sdiff.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,h2⟩,a⟩,eq,hv⟩))

end A403799
