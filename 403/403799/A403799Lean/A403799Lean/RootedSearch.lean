import A403799Lean.FivePoints

/-! The precise projection searched on 14 points. No colour table is
needed to state the exclusion of surviving candidate families. -/
namespace A403799
open Finset
abbrev Family := Finset (PairSet 14)
def leftover (A : Family) := (univ : Finset (Fin 14)) \ A.biUnion support
def inner (P A : Family) := P.filter fun p => support p ⊆ leftover A
def MatchTail (P : Family) (M : PairSet 14) (S : Finset (Fin 12))
    (A : Fin 12 → Family) : Prop :=
  let R := P \ S.biUnion A
  R.card = 4 ∧ Set.PairwiseDisjoint (↑R : Set (PairSet 14)) support ∧ leftover R ∈ M

def Survives14 (P : Family) (M : PairSet 14) : Prop :=
  ∃ (S : Finset (Fin 12)) (A : Fin 12 → Family) (v : Fin 12 → Fin 14),
    (S.card = 9 ∨ (S.card = 8 ∧ MatchTail P M S A)) ∧
    (∀ i ∈ S, A i ⊆ P ∧ (A i).card = 3 ∧
      Set.PairwiseDisjoint (↑(A i) : Set (PairSet 14)) support ∧
      (inner P (A i)).card = 2 ∧ ∀ p ∈ inner P (A i), v i ∈ support p) ∧
    Set.InjOn v ↑S ∧ Set.PairwiseDisjoint (↑S : Set (Fin 12)) A ∧
    Set.PairwiseDisjoint (↑S : Set (Fin 12)) (fun i => inner P (A i)) ∧
    ∀ D ⊆ S, ∀ p ∈ P, p ∉ D.biUnion (fun i => inner P (A i)) → ¬ support p ⊆ D.image v

variable {f : Coloring 14 12}

lemma outside_free {n k} {c : Coloring n k} {i : Fin k} {e : Finset (Fin n)}
    (a : e ∈ outside c) (b : c e = i) : e ⊆ freePoints c i := by
  intro x hx
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro h
  obtain ⟨p,hp,hx'⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (alone_disjoint (c := c) (p := p) (i := i) (e := e)
    hp (alone_outside (c := c) (e := e) a) b) hx' hx

lemma center_inner {n k} {c : Coloring n k} {i : Fin k} {v : Fin n}
    (hn : 4 ≤ n) (hc : Valid c) (h : (freePoints c i).card = 5)
    (one : ∀ j, deg c v j = 0 → j = i) (two : (centered c v).card = 2) :
    inside c (freePoints c i) = centered c v := by
  have sub : centered c v ⊆ inside c (freePoints c i) := by
    intro p hp
    have e := one _ (base_missing c hn hc hp)
    have hs := base_free (c := c) (i := i) (p := p) (v := v) hn hc hp e
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,mem_univ _,hp⟩,hs⟩
  obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp two
  have a := sub (show p ∈ centered c v by rw [eq]; simp)
  have b := sub (show q ∈ centered c v by rw [eq]; simp)
  exact (five_points (c := c) (s := freePoints c i) (p := p) (q := q)
    hn hc h a b ne).2.2.trans eq.symm

def LastEdge {n k} (c : Coloring n k) (i : Fin k) : Prop :=
  freePoints c i ∈ outside c

lemma last_edge {n k} {c : Coloring n k} (hn : 4 ≤ n) (hc : Valid c) (i : Fin k)
    (h : n - 3*numCenters c i = 2) (w : spare c i = 1) :
    LastEdge c i := by
  unfold LastEdge
  have hex : ∃ e ∈ outside c, c e = i := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < spare c i by omega)
    exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩
  obtain ⟨e,a,b⟩ := hex
  have he := outside_free (c := c) (e := e) (i := i) a b
  have eq := eq_of_subset_of_card_le he ((free_size hn hc i).trans
    (h.trans (alone_outside a).1.symm)).le
  rw [← eq]; exact a

lemma matchTail_intro {P : Family} {M : PairSet 14} {S : Finset (Fin 12)}
    {A : Fin 12 → Family} {R : Family}
    (eq : R = P \ S.biUnion A) (h : R.card = 4)
    (hd : Set.PairwiseDisjoint (↑R : Set (PairSet 14)) support)
    (hm : univ \ R.biUnion support ∈ M) : MatchTail P M S A := by
  subst R
  exact ⟨h,hd,hm⟩

lemma tail_size {n k} {c : Coloring n k} {S : Finset (Fin k)}
    (h8 : S.card = 8) (h : ∀ i ∈ S, numCenters c i = 3) :
    (S.biUnion (armSet c)).card = 24 := by
  rw [card_biUnion]
  · have a : ∀ i ∈ S, (armSet c i).card = 3 := fun i hi => (arms_size c i).trans (h i hi)
    rw [sum_congr rfl a,sum_const,h8]; decide
  · intro i _ l _ ne
    exact disjoint_left.mpr fun _ a b => ne (arm_unique c a b)

lemma tail_eq {n k} {c : Coloring n k} {S : Finset (Fin k)} {j}
    (h8 : S.card = 8) (h : ∀ i ∈ S, numCenters c i = 3) (hj : numCenters c j = 4)
    (t : (allCherries c).card = 28) :
    armSet c j = allCherries c \ S.biUnion (armSet c) := by
  have sub : S.biUnion (armSet c) ⊆ allCherries c := by
    intro p hp
    obtain ⟨_,_,a⟩ := mem_biUnion.mp hp
    exact (arm_mem c a).1
  apply eq_of_subset_of_card_le
  · intro p hp
    refine mem_sdiff.mpr ⟨(arm_mem c hp).1,?_⟩
    intro hh
    obtain ⟨i,hi,ha⟩ := mem_biUnion.mp hh
    have a := h i hi
    rw [arm_unique c ha hp,hj] at a
    contradiction
  · rw [card_sdiff_of_subset sub,tail_size h8 h,t,arms_size,hj]

set_option maxHeartbeats 460000 in
lemma tail14 (hf : Valid f) (h8 : (type310 f).card = 8)
    {j} (hj : numCenters f j = 4) (wj : spare f j = 1) :
    MatchTail (allCherries f) (outside f) (type310 f) (armSet f) := by
  have eq := tail_eq (c := f) h8 (fun i hi => (mem_filter.mp hi).2.1)
    hj (rooted_of_twelve hf).1
  have hnum : 14 - 3*numCenters f j = 2 := congrArg (fun x : ℕ => 14-3*x) hj
  have hh := last_edge (n := 14) (k := 12) (c := f) (by decide) hf j hnum wj
  refine matchTail_intro (R := armSet f j) eq ((arms_size f j).trans hj)
    (fun _ a _ b ne => arm_partition f (by decide) hf a b ne) ?_
  change LastEdge f j
  exact hh

set_option maxHeartbeats 520000 in
theorem rooted_projection (hf : Valid f) : Survives14 (allCherries f) (outside f) := by
  let S := type310 f
  have t := (rooted_of_twelve hf).1
  have ex : ∀ i, ∃ v : Fin 14, i ∈ S → deg f v i = 0 := by
    intro i
    by_cases hi : i ∈ S
    · have h : missing f i = 1 := (mem_filter.mp hi).2.2.1
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < missing f i by omega)
      exact ⟨v,fun _ => (mem_filter.mp hv).2⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose v hv using ex
  have uniq : ∀ w i j, deg f w i = 0 → deg f w j = 0 → i = j := by
    intro w i j a b
    obtain ⟨l,h⟩ := card_eq_one.mp (tight_vertex f (by decide) (by decide) hf t w).2
    have g : ∀ k, deg f w k = 0 → k = l := by
      intro k hk
      exact mem_singleton.mp (h ▸ (mem_filter.mpr ⟨mem_univ k,hk⟩ :
        k ∈ univ.filter fun k => deg f w k = 0))
    exact (g i a).trans (g j b).symm
  have eq : ∀ i ∈ S, inner (allCherries f) (armSet f i) = centered f (v i) := by
    intro i hi
    have u : numCenters f i = 3 := (mem_filter.mp hi).2.1
    have sz : (freePoints f i).card = 5 := by rw [free_size (by decide) hf,u]
    have size := (centered_card f (by decide) hf (v i)).trans
      (tight_vertex f (by decide) (by decide) hf t (v i)).1
    exact center_inner (c := f) (i := i) (v := v i) (by decide) hf sz
      (fun j a => uniq _ j i a (hv i hi)) size
  have vinj : Set.InjOn v ↑S := by
    intro i hi j hj e
    exact uniq (v j) i j (e ▸ hv i hi) (hv j hj)
  refine ⟨S,armSet f,v,?_,?_,vinj,?_,?_,?_⟩
  · rcases count310 hf with h|⟨h,j,a,_,b⟩
    · exact Or.inl h
    · exact Or.inr ⟨h,tail14 hf h a b⟩
  · intro i hi
    rw [eq i hi]
    refine ⟨fun _ h => (arm_mem f h).1,(arms_size f i).trans (mem_filter.mp hi).2.1,
      fun _ a _ b ne => arm_partition f (by decide) hf a b ne,
      (centered_card f (by decide) hf _).trans (tight_vertex f (by decide) (by decide) hf t _).1,?_⟩
    intro p hp
    obtain ⟨x,y,_,_,_,rfl,_⟩ := center_fields hp
    rw [support_pair]; simp
  · intro i _ j _ ne
    exact disjoint_left.mpr fun _ a b => ne (arm_unique f a b)
  · intro i hi j hj ne
    change Disjoint (inner (allCherries f) (armSet f i)) (inner (allCherries f) (armSet f j))
    rw [eq i hi,eq j hj]
    exact center_disjoint f (mem_univ (v i)) (mem_univ (v j)) (fun e => ne (vinj hi hj e))
  · intro D sub p hp hno hs
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hp
    have a : w ∈ support p := by
      obtain ⟨x,y,_,_,_,rfl,_⟩ := center_fields hw
      rw [support_pair]; simp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs a)
    exact hno (mem_biUnion.mpr ⟨i,hi,by rw [eq i (sub hi)]; exact hw⟩)
end A403799
