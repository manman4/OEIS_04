import A404254Lean.Term25.Incidence

/-! The degree-12 conclusions require both earlier branches at every center. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s H M : Vertices} {x v : ℕ}

def Band (G : Graph) (s : Vertices) := ∀ x ∈ s, 12 ≤ (G.nbr s x).card ∧ (G.nbr s x).card ≤ 13

noncomputable def lowSet (G : Graph) (s : Vertices) :=
  s.filter fun v => (G.nbr s v).card = 12

theorem parity (d : Band G s) (n : s.card = 25) :
    0 < (lowSet G s).card ∧ (lowSet G s).card % 2 = 1 := by
  have h : (∑ v ∈ s, (G.nbr s v).card) + (lowSet G s).card = 325 := by
    rw [lowSet,card_eq_sum_ones,sum_filter,← sum_add_distrib]
    have e (v) (m : v ∈ s) : (G.nbr s v).card +
        (if (G.nbr s v).card = 12 then 1 else 0) = 13 := by
      have := d v m
      split <;> omega
    rw [sum_congr rfl e,sum_const,n]
    rfl
  obtain ⟨k,hk⟩ := G.degree_sum s
  omega

def Four (G : Graph) (s I : Vertices) := I ⊆ s ∧ I.card = 4 ∧ G.indep I

structure Unavoidable (G : Graph) (s : Vertices) : Prop where
  existsFour : ∀ v ∈ lowSet G s, ∃ I, Four G s I ∧ v ∈ I
  forced : ∀ v ∈ lowSet G s, ∀ I, Four G s I → v ∈ I

theorem only_branch
    (first : ∀ v ∈ lowSet G s, ¬G.alphaLE (G.miss s v) 2)
    (second : ∀ v ∈ lowSet G s, ¬G.alphaLE (G.miss s v) 2 →
      ∀ I, Four G s I → v ∉ I → False) : Unavoidable G s := by
  constructor
  · intro v m
    obtain ⟨u,hu,c,i⟩ := not_not.mp (mt alpha_iff.mpr (first _ m))
    exact ⟨insert v u,⟨insert_subset (mem_filter.mp m).1 (Subset.trans hu (G.miss_subset s v)),
      by rw [card_insert_of_notMem (miss_excludes hu),c],miss_indep_extend hu i⟩,
      mem_insert_self ..⟩
  · exact fun v m I h => Classical.byContradiction (second v m (first v m) I h)

theorem low_count (d : Band G s) (n : s.card = 25) (a : Unavoidable G s) :
    G.indep (lowSet G s) ∧ ((lowSet G s).card = 1 ∨ (lowSet G s).card = 3) := by
  obtain ⟨p,q⟩ := parity d n
  obtain ⟨v,m⟩ := card_pos.mp p
  obtain ⟨I,h,_⟩ := a.existsFour v m
  have sub : lowSet G s ⊆ I := fun x hx => a.forced x hx I h
  have := (card_le_card sub).trans_eq h.2.1
  exact ⟨indep_sub sub h.2.2,by omega⟩

theorem others (d : Band G s) (n : s.card = 25) (a : Unavoidable G s)
    (m : v ∈ lowSet G s) :
    G.alphaLE (s.erase v) 3 ∧ ∀ x ∈ G.nbr s v, (G.nbr s x).card = 13 := by
  constructor
  · apply alpha_iff.mpr
    rintro ⟨I,t,c,i⟩
    exact notMem_erase _ _ (t (a.forced v m I ⟨Subset.trans t (erase_subset ..),c,i⟩))
  intro x h
  obtain ⟨u,e⟩ := mem_filter.mp h
  have k : (G.nbr s x).card ≠ 12 :=
    fun z => (low_count d n a).1 m (mem_filter.mpr ⟨u,z⟩) e
  have := d x u
  omega

theorem degree_cut (m : v ∈ s) (G : Graph) (x : ℕ) :
    (G.nbr s x).card = (G.nbr (G.nbr s v) x).card + (G.nbr (G.miss s v) x).card +
      if G.adj x v then 1 else 0 := by
  obtain ⟨e,j,o,_⟩ := partition G m
  conv => lhs; rw [← e]
  unfold nbr
  rw [filter_insert,filter_union]
  have dj := j.mono (filter_subset (G.adj x) _) (filter_subset (G.adj x) _)
  have out : v ∉ (G.nbr s v).filter (G.adj x) ∪ (G.miss s v).filter (G.adj x) :=
    fun h => o (union_subset_union (filter_subset ..) (filter_subset ..) h)
  unfold nbr at out dj
  split
  · rw [card_insert_of_notMem out,card_union_of_disjoint dj]
  · rw [card_union_of_disjoint dj,Nat.add_zero]

theorem column (d : Band G s) (m : v ∈ s) (u : x ∈ G.miss s v) :
    12 ≤ (G.nbr (G.nbr s v) x).card + (G.nbr (G.miss s v) x).card ∧
    (G.nbr (G.nbr s v) x).card + (G.nbr (G.miss s v) x).card ≤ 13 := by
  have h := d x (mem_filter.mp u).1
  have e : ¬G.adj x v := fun k => (mem_filter.mp u).2.2 (G.symm k)
  rwa [degree_cut m G x,if_neg e,Nat.add_zero] at h

theorem row (b : Bad G s) (d : Band G s) (m : v ∈ s) (u : x ∈ G.nbr s v) :
    let w := (G.nbr (G.miss s v) x).card
    let k := (G.nbr (G.nbr s v) x).card
    4 ≤ w ∧ 11 ≤ k+w ∧ k+w ≤ 12 ∧ k ≤ 7 := by
  have h := d x (mem_filter.mp u).1
  rw [degree_cut m G x,if_pos (G.symm (mem_filter.mp u).2)] at h
  have l := ((b.inside m (Subset.refl _)).2 x u).2
  dsimp only
  omega

theorem row_weight (b : Bad G s) (d : Band G s) (n : s.card = 25)
    (a : Unavoidable G s) (m : v ∈ lowSet G s) (u : x ∈ G.nbr s v) :
    let w := (G.nbr (G.miss s v) x).card
    (G.nbr (G.nbr s v) x).card + w = 12 ∧
    (G.miss (G.nbr s v) x).card + 1 = w ∧ 5 ≤ w ∧ w ≤ 9 := by
  obtain ⟨z,k⟩ := others d n a m
  obtain ⟨h,c⟩ := mem_filter.mp m
  have f := nbr_free h b.free
  have j := k x u
  rw [degree_cut h G x,if_pos (G.symm (mem_filter.mp u).2)] at j
  have ha : G.alphaLE (G.nbr s v) 3 :=
    alpha_sub (subset_erase.mpr ⟨G.nbr_subset s v,G.nbr_excludes s v⟩) z
  have small : (G.miss (G.nbr s v) x).card < 9 :=
    lt_of_not_ge (fun l => alpha_iff.mp (miss_alpha ha u)
      (ramsey_nine (free_sub (G.miss_subset _ _) f) l))
  have := G.card_nbr_add_miss u
  have bound := (nbr_small u f (hits_sub (G.nbr_subset s v) b.hits)).2
  dsimp only
  omega

end A404254Lean.Term25
