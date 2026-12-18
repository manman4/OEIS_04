import A403799Lean.LinkSeed
import A403799Lean.RootTransfer
import A403799Lean.Ordered
import A403799Lean.SearchEnd
import A403799Lean.Orbits

/-! A403799 on the interval 4..15, conditional on the explicit finite checks. -/
namespace A403799

open Finset

/-- Blocks through the new point are encoded by their two old
points. The last two clauses cover root pairs and old pairs. -/
def Completed (T : Blocks 14) (M : PairSet 14) :=
  (∀ s ∈ T, s.card = 3) ∧ (∀ e ∈ M, e.card = 2) ∧
  (∀ v : Fin 14, ∃! e, e ∈ M ∧ v ∈ e) ∧
  ∀ e ∈ edges (univ : Finset (Fin 14)), ∃! s, s ∈ T ∪ M ∧ e ⊆ s

theorem completion {P M} (h : Rooted P M) : Completed (packed P) M := by
  have two : ∀ e ∈ M, e.card = 2 := by
    intro e he
    rw [h.2.2.1] at he
    exact (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  refine ⟨?_,two,?_,?_⟩
  · intro s hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    exact h.1 p hp
  · intro v
    obtain ⟨e,he⟩ := card_eq_one.mp (h.2.2.2 v)
    refine ⟨e,mem_filter.mp (show e ∈ M.filter (v ∈ ·) by rw [he]; simp),?_⟩
    intro a ha
    have hit : a ∈ M.filter (v ∈ ·) := mem_filter.mpr ha
    rwa [he,mem_singleton] at hit
  · intro e he
    have sz := (mem_powersetCard.mp he).2
    have sub : ∀ s ∈ M, e ⊆ s → s = e := by
      intro s hs le
      exact (eq_of_subset_of_card_le le (by rw [two s hs,sz])).symm
    by_cases hit : e ∈ P.biUnion triEdges
    · obtain ⟨p,hp,ep⟩ := mem_biUnion.mp hit
      refine ⟨support p,⟨mem_union_left _ (mem_image_of_mem support hp),
        (mem_powersetCard.mp ep).1⟩,?_⟩
      rintro s ⟨hs,le⟩
      rcases mem_union.mp hs with t|a
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp t
        by_cases eq : p = q
        · rw [eq]
        exact (disjoint_left.mp (h.2.1 hp hq eq) ep (mem_powersetCard.mpr ⟨le,sz⟩)).elim
      · rw [sub s a le,h.2.2.1] at a
        exact ((mem_sdiff.mp a).2 hit).elim
    · have em : e ∈ M := by rw [h.2.2.1]; exact mem_sdiff.mpr ⟨he,hit⟩
      refine ⟨e,⟨mem_union_right _ em,Subset.rfl⟩,?_⟩
      rintro s ⟨hs,le⟩
      rcases mem_union.mp hs with t|a
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp t
        exact (hit (mem_biUnion.mpr ⟨p,hp,mem_powersetCard.mpr ⟨le,sz⟩⟩)).elim
      exact sub _ a le

/-- Delete the root and the triples already committed, including
the link of the second point. Any remaining pair may be the pivot.
All three pairs of its true completing triple are still available. -/
def STSBranch (T : Blocks 14) (M : PairSet 14) : Prop :=
  ∀ A ⊆ T, Peels (fun s e => e ∈ edges s) (fun s => s.card = 3)
    (fun _ _ => True) (T \ A) ((edges univ \ M) \ A.biUnion edges)

theorem sts_branch {T M} (h : Completed T M) : STSBranch T M := by
  intro A sub
  apply peel_cover
  · exact fun _ hs => h.1 _ (mem_sdiff.mp hs).1
  · intro s hs
    obtain ⟨e,he,eq⟩ := exists_subset_card_eq
      (show 2 ≤ s.card by rw [h.1 _ (mem_sdiff.mp hs).1]; decide)
    exact ⟨e,mem_powersetCard.mpr ⟨he,eq⟩⟩
  · intro s hs e he
    obtain ⟨st,sa⟩ := mem_sdiff.mp hs
    obtain ⟨es,sz⟩ := mem_powersetCard.mp he
    have eu : e ∈ edges (univ : Finset (Fin 14)) := mem_powersetCard.mpr ⟨subset_univ _,sz⟩
    have uniq := h.2.2.2 e eu
    have one : s ∈ T ∪ M ∧ e ⊆ s := ⟨mem_union_left _ st,es⟩
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨eu,?_⟩,?_⟩
    · intro em
      have eq := uniq.unique one (show e ∈ T ∪ M ∧ e ⊆ e from ⟨mem_union_right _ em,Subset.refl _⟩)
      have three := h.1 s st
      rw [eq,sz] at three
      contradiction
    · intro ea
      obtain ⟨t,ta,et⟩ := mem_biUnion.mp ea
      have eq := uniq.unique one (show t ∈ T ∪ M ∧ e ⊆ t from
        ⟨mem_union_left _ (sub ta),(mem_powersetCard.mp et).1⟩)
      exact sa (eq.symm ▸ ta)
  · intro e he
    obtain ⟨eu,ea⟩ := mem_sdiff.mp he
    obtain ⟨ep,em⟩ := mem_sdiff.mp eu
    have sz := (mem_powersetCard.mp ep).2
    obtain ⟨s,⟨sm,es⟩,uniq⟩ := h.2.2.2 e ep
    have st : s ∈ T := by
      refine (mem_union.mp sm).resolve_right (fun hm => em ?_)
      have eq := eq_of_subset_of_card_le es (by rw [sz,h.2.1 s hm])
      exact eq.symm ▸ hm
    have hit : e ∈ edges s := mem_powersetCard.mpr ⟨es,sz⟩
    refine ⟨s,⟨mem_sdiff.mpr ⟨st,fun sa => ea (mem_biUnion.mpr ⟨s,sa,hit⟩)⟩,hit⟩,?_⟩
    intro t ht
    exact uniq t ⟨mem_union_left _ (mem_sdiff.mp ht.1).1,(mem_powersetCard.mp ht.2).1⟩

/-- Finite data only: a key is a full relabelled STS. The last check
deletes each root after moving it to zero, as in the rooted search. -/
structure RootRecords (templates : Fin 4 → Blocks 14) (R : Finset (Blocks 15))
    (lab : Blocks 15 → Fin 15 → Equiv.Perm (Fin 15)) : Prop where
  links : LinkChecks templates
  keys : ∀ t T, seed14 (templates t) ⊆ T → Completed T fixedPairs →
    STSBranch T fixedPairs → ∃ U ∈ R, ∃ p q : Equiv.Perm (Fin 15),
      relabel p (adjoinRoot T fixedPairs) = relabel q U
  root : ∀ U ∈ R, ∀ r, lab U r r = 0
  test : ∀ U ∈ R, ∀ r P M, Rooted P M →
    packed P = dropRoot (relabel (lab U r) U) → ¬ Ordered14 P M

def Negative14 := ∃ templates R lab, RootRecords templates R lab

theorem lower14 (checked : Negative14) : ¬ Feasible 14 12 := by
  rintro ⟨f,hf⟩
  obtain ⟨templates,R,lab,data⟩ := checked
  have h := completion (rooted_of_twelve hf).2.2
  obtain ⟨a,ha⟩ := data.links.first _ h.2.1 h.2.2.1
  have ga := push_valid a f hf
  have fixed : outside (push a f) = fixedPairs := (push_outside a hf).trans ha
  have rooted := (rooted_of_twelve ga).2.2
  rw [fixed] at rooted
  obtain ⟨b,t,hb,sub⟩ := second_seed data.links rooted
  let c := push b (push a f)
  have hc : Valid c := push_valid b _ ga
  have ct := completion (rooted_of_twelve hc).2.2
  have fm : outside c = fixedPairs := by unfold c; rw [push_outside b ga,fixed,hb]
  rw [fm] at ct
  rw [← push_triangles b _ (by decide) ga] at sub
  obtain ⟨U,hu,p,q,key⟩ := data.keys t _ sub ct (sts_branch ct)
  let u := p.trans q.symm
  let r := u 0
  have eq : relabel u (adjoinRoot (packed (allCherries c)) fixedPairs) = U :=
    (sts_collision key).1
  obtain ⟨g,drop⟩ := root_transfer ct.1 (u.trans (lab U r)) (data.root U hu r)
  rw [relabel_trans,eq] at drop
  have valid := push_valid g c hc
  refine data.test U hu r _ _ (rooted_of_twelve valid).2.2 ?_ (order_candidates (rooted_projection valid))
  exact (push_triangles g c (by decide) hc).trans drop.symm

structure FiniteChecks : Prop where
  tables : ∀ n, 4 ≤ n → n ≤ 15 → ∃ c : Coloring n (target n), passes c = true
  fourteen : Negative14
  fifteen : Negative15

theorem on_interval (h : FiniteChecks) (n : ℕ) (lo : 4 ≤ n) (hi : n ≤ 15) :
    a n = target n := by
  obtain ⟨c,ok⟩ := h.tables n lo hi
  by_cases small : n ≤ 13
  · exact small_exact lo small c ok
  have high : a n ≤ target n := upper c ok
  have lower : ¬ Feasible n (target n - 1) := by
    have : n = 14 ∨ n = 15 := by omega
    rcases this with rfl|rfl
    · exact lower14 h.fourteen
    · exact lower15 h.fifteen
  have : ¬ a n ≤ target n - 1 := mt le_iff.mp lower
  omega

theorem twelve_terms (h : FiniteChecks) :
    [a 4,a 5,a 6,a 7,a 8,a 9,a 10,a 11,a 12,a 13,a 14,a 15] =
      [5,5,5,7,7,8,9,10,11,12,13,14] := by
  have eq := on_interval h
  rw [eq 4 (by decide) (by decide),eq 5 (by decide) (by decide),
    eq 6 (by decide) (by decide),eq 7 (by decide) (by decide),
    eq 8 (by decide) (by decide),eq 9 (by decide) (by decide),
    eq 10 (by decide) (by decide),eq 11 (by decide) (by decide),
    eq 12 (by decide) (by decide),eq 13 (by decide) (by decide),
    eq 14 (by decide) (by decide),eq 15 (by decide) (by decide)]
  rfl
end A403799
