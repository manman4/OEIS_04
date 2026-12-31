import A404254Lean.Term25.High

/-! The center lies in no independent four. The smaller degree cap for members
of a four is needed only for the second row bound. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s A I P J : Vertices} {x y v : ℕ}

theorem high_rest (b : Bad G s) (m : v ∈ s) (n : s.card = 25)
    (d : (G.nbr s v).card = 14) (a : G.alphaLE (G.miss s v) 2) (u : x ∈ G.miss s v) :
    ¬G.compl.tri (G.miss s v) ∧ G.clique (G.miss (G.miss s v) x) ∧
      (G.miss (G.miss s v) x).card ≤ 4 ∧ 5 ≤ (G.nbr (G.miss s v) x).card := by
  have q : G.clique (G.miss (G.miss s v) x) := by
    intro i p j r e
    by_contra z
    have l := miss_alpha a u _ (insert_subset p (singleton_subset_iff.mpr r)) (indep_pair z)
    simp [e] at l
  have k := b.free _ (Subset.trans (G.miss_subset ..) (G.miss_subset ..)) q
  have := G.card_nbr_add_miss u
  have := high_size m n d
  exact ⟨free_three_iff.mp (compl_free a),q,by omega,by omega⟩

theorem high_sizes (b : Bad G s) (m : v ∈ s) (n : s.card = 25)
    (d : (G.nbr s v).card = 14) (a : G.alphaLE (G.miss s v) 2) (u : x ∈ G.miss s v)
    (all : Cap G s 14) (lower : ∀ I, Four G s I → x ∈ I → (G.nbr s x).card ≤ 13) :
    (G.nbr (G.nbr s v) x).card ≤ 9 ∧
    (¬G.alphaLE (G.nbr s v \ G.nbr (G.nbr s v) x) 2 → (G.nbr (G.nbr s v) x).card ≤ 8) := by
  have l := (high_rest b m n d a u).2.2.2
  have mx := (mem_filter.mp u).1
  have eq := degree_cut m G x
  have := all x mx
  refine ⟨by omega,?_⟩
  intro z
  obtain ⟨I,t,c,i⟩ := not_not.mp (mt alpha_iff.mpr z)
  have o : x ∉ I := fun h => (mem_filter.mp u).2.2
    (mem_filter.mp (mem_sdiff.mp (t h)).1).2
  have p : I ⊆ G.miss s x := by
    intro j mj
    obtain ⟨k,w⟩ := mem_sdiff.mp (t mj)
    exact mem_filter.mpr ⟨(mem_filter.mp k).1,fun e => o (e ▸ mj),fun g => w (mem_filter.mpr ⟨k,g⟩)⟩
  have h := lower (insert x I) ⟨insert_subset mx (Subset.trans p (G.miss_subset ..)),
    by rw [card_insert_of_notMem o,c],miss_indep_extend p i⟩ (mem_insert_self ..)
  omega

theorem thin_sub (a : SeesTwo G s) (u : x ∈ s) (w : y ∈ s)
    (d : x ≠ y) (e : ¬G.adj x y) (t : A ⊆ G.miss s x ∩ G.miss s y) :
    Thin G A :=
  fun _ m => (card_le_card (filter_subset_filter _ t)).trans (a.matching u w d e (t m))

theorem high_gaps (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (u : x ∈ G.miss s v) (w : y ∈ G.miss s v) (d : x ≠ y) (e : ¬G.adj x y) :
    let D := gaps G {x,y} (G.nbr s v)
    Thin G D ∧ ∀ P ⊆ D, P.card = 2 → G.indep P →
      ∀ J ⊆ G.nbr s v, J.card = 4 → G.indep J → ¬Disjoint P J := by
  have dj := (partition G m).2.1
  have sub : gaps G {x,y} (G.nbr s v) ⊆ G.miss s x ∩ G.miss s y := by
    intro z hz
    obtain ⟨k,h⟩ := mem_filter.mp hz
    have i := (mem_filter.mp k).1
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨i,fun q => disjoint_left.mp dj (q ▸ k) u,
      h x (by simp)⟩,mem_filter.mpr ⟨i,fun q => disjoint_left.mp dj (q ▸ k) w,h y (by simp)⟩⟩
  have mx := (mem_filter.mp u).1
  have my := (mem_filter.mp w).1
  refine ⟨thin_sub a mx my d e sub,?_⟩
  intro P p c i J j k g dis
  have h := Subset.trans p sub
  have t : P ⊆ G.miss s y := Subset.trans h inter_subset_right
  have r : insert y P ⊆ G.miss s x := insert_subset (mem_filter.mpr ⟨my,d.symm,e⟩)
    (Subset.trans h inter_subset_left)
  have f := miss_indep_extend r (miss_indep_extend t i)
  apply b.meet (insert_subset mx (Subset.trans r (G.miss_subset ..)))
    (Subset.trans j (G.nbr_subset ..)) f g
    (by rw [card_insert_of_notMem (miss_excludes r),card_insert_of_notMem (miss_excludes t),c]) k
  apply disjoint_left.mpr
  intro z hz l
  rcases mem_insert.mp hz with rfl|q
  · exact disjoint_left.mp dj (j l) u
  rcases mem_insert.mp q with rfl|q
  · exact disjoint_left.mp dj (j l) w
  exact disjoint_left.mp dis q l

end A404254Lean.Term25
