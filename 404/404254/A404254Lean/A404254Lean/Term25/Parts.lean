import A404254Lean.Term25.Incidence

/-! The complement of a matching, including its singleton parts. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {D P Q : Vertices} {x y : ℕ}

def Thin (G : Graph) (D : Vertices) := ∀ x ∈ D, (G.miss D x).card ≤ 1

noncomputable def part (G : Graph) (D : Vertices) (x : ℕ) := D \ G.nbr D x
noncomputable def parts (G : Graph) (D : Vertices) := D.image (part G D)

theorem part_iff : y ∈ part G D x ↔ y ∈ D ∧ ¬G.adj x y := by
  simp only [part,mem_sdiff,nbr,mem_filter]
  tauto

theorem part_mem (G : Graph) (m : x ∈ D) : x ∈ part G D x :=
  part_iff.mpr ⟨m,G.loop x⟩

theorem Thin.same (h : Thin G D) (m : x ∈ D) (p : y ∈ part G D x) :
    part G D y = part G D x := by
  obtain ⟨n,e⟩ := part_iff.mp p
  by_cases eq : x = y
  · rw [eq]
  have l {i j : ℕ} (a : i ∈ D) (b : j ∈ D) (ne' : i ≠ j) (r : ¬G.adj i j) :
      part G D i ⊆ part G D j := by
    intro z hz
    obtain ⟨k,f⟩ := part_iff.mp hz
    by_cases d : z = i
    · exact part_iff.mpr ⟨k,by rw [d]; exact fun w => r (G.symm w)⟩
    have t := card_le_one.mp (h _ a) z (mem_filter.mpr ⟨k,d,f⟩) j
      (mem_filter.mpr ⟨b,ne'.symm,r⟩)
    rw [t]
    exact part_mem G b
  exact Subset.antisymm (l n m (Ne.symm eq) (fun w => e (G.symm w))) (l m n eq e)

theorem Thin.data (h : Thin G D) (p : P ∈ parts G D) :
    P ⊆ D ∧ G.indep P ∧ 1 ≤ P.card ∧ P.card ≤ 2 ∧ ∀ x ∈ P, part G D x = P := by
  obtain ⟨x,m,rfl⟩ := mem_image.mp p
  refine ⟨sdiff_subset,?_,card_pos.mpr ⟨x,part_mem G m⟩,?_,fun _ => h.same m⟩
  · intro i hi j hj
    exact (part_iff.mp (show j ∈ part G D i by rwa [h.same m hi])).2
  have t : part G D x ⊆ insert x (G.miss D x) := by
    intro i hi
    obtain ⟨a,b⟩ := part_iff.mp hi
    by_cases d : i = x
    · exact mem_insert.mpr (.inl d)
    exact mem_insert_of_mem (mem_filter.mpr ⟨a,d,b⟩)
  exact (card_le_card t).trans ((card_insert_le ..).trans (Nat.succ_le_succ (h x m)))

theorem Thin.apart (h : Thin G D) (p : P ∈ parts G D) (q : Q ∈ parts G D) (d : P ≠ Q) :
    Disjoint P Q ∧ ∀ x ∈ P, ∀ y ∈ Q, G.adj x y := by
  have l := (h.data p).2.2.2.2
  have r := (h.data q).2.2.2.2
  have dj : Disjoint P Q := disjoint_left.mpr fun _ i j => d ((l _ i).symm.trans (r _ j))
  refine ⟨dj,?_⟩
  intro i hi j hj
  by_contra e
  have t : j ∈ part G D i := part_iff.mpr ⟨(h.data q).1 hj,e⟩
  rw [l _ hi] at t
  exact disjoint_left.mp dj t hj

theorem Thin.missing {r : ℕ} (h : Thin G D) {U : Vertices} (u : U ⊆ D) (f : G.free U r)
    (c : r ≤ (parts G D).card) : ∃ P ∈ parts G D, Disjoint P U := by
  by_contra z
  let R := U.powerset.filter G.clique
  have spec (K) : K ∈ R ↔ K ⊆ U ∧ G.clique K := by simp [R]
  obtain ⟨K,m,t⟩ := exists_max_image R Finset.card
    ⟨∅,(spec _).mpr ⟨empty_subset _,by intro i e; simp at e⟩⟩
  obtain ⟨k,g⟩ := (spec K).mp m
  have cover : parts G D ⊆ K.image (part G D) := by
    intro P hp
    obtain ⟨x,xp,xu⟩ := not_disjoint_iff.mp (show ¬Disjoint P U from fun e => z ⟨P,hp,e⟩)
    by_contra o
    have r (i) (mi : i ∈ K) : G.adj x i := by
      by_contra e
      have ip : i ∈ part G D x := part_iff.mpr ⟨u (k mi),e⟩
      rw [(h.data hp).2.2.2.2 x xp] at ip
      exact o (mem_image.mpr ⟨i,mi,(h.data hp).2.2.2.2 i ip⟩)
    have l : G.clique (insert x K) := by
      intro i hi j hj ne'
      rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
      · exact (ne' rfl).elim
      · exact r _ b
      · exact G.symm (r _ a)
      · exact g a b ne'
    have d := t _ ((spec _).mpr ⟨insert_subset xu k,l⟩)
    rw [card_insert_of_notMem (show x ∉ K from fun a => G.loop _ (r x a))] at d
    omega
  exact (Nat.not_le.mpr (f K k g)) (c.trans ((card_le_card cover).trans card_image_le))

theorem Thin.shape (h : Thin G D) (f : G.free D 5) (d : 7 ≤ D.card) :
    (parts G D).card = 4 ∧
    D.card = 4 + ((parts G D).filter fun P => P.card = 2).card ∧ D.card ≤ 8 := by
  have upper : (parts G D).card < 5 := by
    by_contra! e
    obtain ⟨P,p,k⟩ := h.missing (Subset.refl _) f e
    obtain ⟨u,_,l,_⟩ := h.data p
    obtain ⟨x,i⟩ := card_pos.mp l
    exact disjoint_left.mp k i (u i)
  have cover : (parts G D).biUnion id = D := by
    ext i
    constructor
    · intro hi
      obtain ⟨P,p,t⟩ := mem_biUnion.mp hi
      exact (h.data p).1 t
    · exact fun m => mem_biUnion.mpr ⟨part G D i,mem_image_of_mem _ m,part_mem G m⟩
  have sum : D.card = (parts G D).card + ((parts G D).filter fun P => P.card = 2).card := by
    conv => lhs; rw [← cover]
    rw [card_biUnion (show ((parts G D) : Set Vertices).PairwiseDisjoint id from
      fun _ p _ q ne' => (h.apart p q ne').1)]
    conv => rhs; rw [card_eq_sum_ones,card_eq_sum_ones,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro P p
    obtain ⟨_,_,l,u,_⟩ := h.data p
    change P.card = 1 + _
    split <;> omega
  have := card_filter_le (parts G D) (fun P : Vertices => P.card = 2)
  exact ⟨by omega,by omega,by omega⟩

theorem Thin.other (h : Thin G D) (f : G.free D 5) (d : 7 ≤ D.card) (P : Vertices) :
    ∃ Q ∈ parts G D, Q.card = 2 ∧ P ≠ Q := by
  have l := (h.shape f d).2.1
  by_contra no
  have sub : ((parts G D).filter fun Q => Q.card = 2) ⊆ {P} := by
    intro Q q
    obtain ⟨m,c⟩ := mem_filter.mp q
    exact mem_singleton.mpr (Eq.symm (Classical.byContradiction fun e => no ⟨Q,m,c,e⟩))
  have := card_le_card sub
  rw [card_singleton] at this
  omega

end A404254Lean.Term25
