import A401266Lean.Forced

/-! On a non-backtracking walk of six steps the two alternating triples
share a pair. This forces a return to the starting point. -/

namespace A401266Lean
open Finset

variable {H : Family} {V : Points} {a b c d e f' g : ℕ}

theorem System.same_third (h : System V H) (hab : a ≠ b)
    (hc : insert c ({a,b} : Points) ∈ H) (hd : insert d ({a,b} : Points) ∈ H) :
    c = d := by
  have hp : ({a,b} : Points).card = 2 := card_eq_two.mpr ⟨_,_,hab,rfl⟩
  have hn : c ∉ ({a,b} : Points) := by
    intro hm
    rw [insert_eq_of_mem hm] at hc
    have := h.triple _ hc
    omega
  have he := linear_iff_unique_pair.mp h.linear _ hp _ hc _ hd
    (subset_insert _ _) (subset_insert _ _)
  exact (mem_insert.mp (show c ∈ insert d ({a,b} : Points) by rw [← he]; simp)).resolve_right hn

theorem BadEleven.only_two (bad : BadEleven V H) (hab : Link V H a b)
    (hac : Link V H a c) (hn : b ≠ c) {x : ℕ} (hx : Link V H a x) :
    x = b ∨ x = c := by
  obtain ⟨d,hd,hda⟩ := bad.extend hab.flip
  obtain ⟨e,he,heb⟩ := bad.extend hd.flip
  have pair (y : ℕ) (hy : Link V H a y) (hne : y ≠ b) :
      insert y ({b,e} : Points) ∈ H := by
    have h := (bad.force hy hab.flip hd he hne hda.symm heb).2
    rwa [insert_comm] at h
  exact or_iff_not_imp_left.mpr fun hxb => bad.sys.same_third heb.symm
    (pair x hx hxb) (pair c hac hn.symm)

theorem BadEleven.degree_two (bad : BadEleven V H) (hab : Link V H a b) :
    degree (unused H V) a = 2 := by
  obtain ⟨c,hc,hn⟩ := bad.extend hab
  have he : Graph.adj (unused H V) V a = {b,c} := by
    ext x
    simp only [mem_insert,mem_singleton]
    constructor
    · exact fun hx => bad.only_two hab hc hn.symm (Graph.mem_adj.mp hx).2
    · rintro (rfl|rfl)
      · exact hab.adj
      · exact hc.adj
  rw [← Graph.adj_card (G := unused H V) (V := V) (filter_subset _ _),he]
  exact card_eq_two.mpr ⟨_,_,hn.symm,rfl⟩

theorem BadEleven.no_shortcut (bad : BadEleven V H) (hab : Link V H a b)
    (hbc : Link V H b c) : ¬ Link V H a c := by
  intro hac
  exact Graph.avoid_adj (G := unused H V) (filter_subset _ _)
    (bad.sat.no_triangle bad.sys) hab.left _ hbc
    (insert_subset hab.adj (singleton_subset_iff.mpr hac.adj))

theorem BadEleven.return_six (bad : BadEleven V H)
    (ab : Link V H a b) (bc : Link V H b c) (cd : Link V H c d)
    (de : Link V H d e) (ef : Link V H e f') (fg : Link V H f' g)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (df : d ≠ f') (eg : e ≠ g) : a = g := by
  have ha := (bad.force ab.flip bc.flip cd de ac bd ce.symm).2
  have hg := (bad.force cd.flip de.flip ef fg ce df eg.symm).2
  apply bad.sys.same_third ce
  · rwa [insert_comm] at ha
  · have he : insert g ({c,e} : Points) = insert e ({c,g} : Points) := by
      ext; simp only [mem_insert,mem_singleton]; tauto
    rwa [he]

def ClosedUnder (V : Points) (H : Family) (U : Points) : Prop :=
  ∀ x ∈ U, ∀ y, Link V H x y → y ∈ U

theorem BadEleven.six_cycle (bad : BadEleven V H) {U : Points}
    (hu : ClosedUnder V H U) (ha : a ∈ U) (ab : Link V H a b) :
    ∃ T ⊆ U, T.card = 6 ∧ ClosedUnder V H T ∧
      ∀ x ∈ T, degree (unused H V) x = 2 := by
  obtain ⟨c,bc,ca⟩ := bad.extend ab.flip
  obtain ⟨d,cd,db⟩ := bad.extend bc.flip
  obtain ⟨e,de,ec⟩ := bad.extend cd.flip
  obtain ⟨f,ef,fd⟩ := bad.extend de.flip
  obtain ⟨g,fg,ge⟩ := bad.extend ef.flip
  have ag := bad.return_six ab bc cd de ef fg ca.symm db.symm ec.symm fd.symm ge.symm
  subst g
  have bf : b ≠ f := (bad.force bc.flip cd.flip de ef db.symm ec.symm fd).1
  have ad : a ≠ d := fun he => bad.no_shortcut ab bc (he.symm ▸ cd.flip)
  have be : b ≠ e := fun he => bad.no_shortcut bc cd (he.symm ▸ de.flip)
  have cf : c ≠ f := fun he => bad.no_shortcut cd de (he.symm ▸ ef.flip)
  have hb := hu _ ha _ ab
  have hc := hu _ hb _ bc
  have hd := hu _ hc _ cd
  have he := hu _ hd _ de
  have hf := hu _ he _ ef
  refine ⟨{a,b,c,d,e,f},?_,?_,?_,?_⟩
  · exact insert_subset ha (insert_subset hb (insert_subset hc
      (insert_subset hd (insert_subset he (singleton_subset_iff.mpr hf)))))
  · simp [ab.ne,ca.symm,ad,ge,fg.ne.symm,bc.ne,db.symm,be,bf,cd.ne,
      ec.symm,cf,de.ne,fd.symm,ef.ne]
  · intro x hx y hy
    simp only [mem_insert,mem_singleton] at hx ⊢
    rcases hx with hx|hx|hx|hx|hx|hx <;> subst x
    · have := bad.only_two ab fg.flip bf hy
      tauto
    · have := bad.only_two ab.flip bc ca.symm hy
      tauto
    · have := bad.only_two bc.flip cd db.symm hy
      tauto
    · have := bad.only_two cd.flip de ec.symm hy
      tauto
    · have := bad.only_two de.flip ef fd.symm hy
      tauto
    · have := bad.only_two ef.flip fg ge.symm hy
      tauto
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with hx|hx|hx|hx|hx|hx <;> subst x
    · exact bad.degree_two ab
    · exact bad.degree_two bc
    · exact bad.degree_two cd
    · exact bad.degree_two de
    · exact bad.degree_two ef
    · exact bad.degree_two fg

end A401266Lean
