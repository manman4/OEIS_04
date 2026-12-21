import A401266Lean.RouteFinalPairs

/-! Completeness of the descending crossing-edge recursion followed by two internal pairs. The order hypothesis concerns local indices only. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace SevenRoutes
variable {R : Points} {E : Family} {k : ℕ}
variable {M N G : Family} {e : ℕ → ℕ}
open RowSearch

inductive Build (edges : Family) : Points → Points → Family → Prop where
  | finish {X M} (last : LastTwo X M) (sub : M ⊆ edges) : Build edges ∅ X M
  | cross {O X M} {i j : ℕ} (oi : i ∈ O) (top : ∀ z ∈ O, z ≤ i) (mem : j ∈ X)
      (low : j < i) (good : ({i,j} : Points) ∈ edges)
      (next : Build edges (O.erase i) (X.erase j) M) : Build edges O X (insert {i,j} M)

theorem replay {O : Points} (m : PairsOn (O ∪ X) M) (sub : M ⊆ E)
    (cover : O ⊆ M.biUnion id) (meet : ∀ p ∈ M, (p ∩ X).Nonempty)
    (size : M.card = O.card + 2) (numbered : ∀ i ∈ O, ∀ j ∈ X, j < i) :
    Build E O X M := by
  induction O using Finset.strongInductionOn generalizing M X with
  | _ O ih =>
    by_cases empty : O = ∅
    · subst O
      simp only [empty_union,card_empty,zero_add] at m size
      exact .finish (last_two m size) sub
    have pos := nonempty_iff_ne_empty.mpr empty
    let i := O.max' pos
    have oi : i ∈ O := max'_mem O pos
    obtain ⟨p,hp,ip⟩ := mem_biUnion.mp (cover oi)
    obtain ⟨j,jm⟩ := meet _ hp
    obtain ⟨jp,jX⟩ := mem_inter.mp jm
    have lt := numbered i oi j jX
    have eq : ({i,j} : Points) = p := eq_of_subset_of_card_le
      (insert_subset ip (singleton_subset_iff.mpr jp))
      (by rw [m.size _ hp,card_eq_two.mpr ⟨_,_,lt.ne.symm,rfl⟩])
    subst p
    have away {q : Points} (hq : q ∈ M.erase {i,j}) {z : ℕ} (hz : z ∈ q) :
        z ≠ i ∧ z ≠ j := by
      have no : z ∉ ({i,j} : Points) :=
        disjoint_left.mp (m.sep (mem_erase.mp hq).2 hp (mem_erase.mp hq).1) hz
      simpa using no
    rw [← insert_erase hp]
    refine .cross oi (fun _ hz => le_max' O _ hz) jX lt (sub hp) ?_
    apply ih _ (erase_ssubset oi) _ ((erase_subset _ _).trans sub)
    · intro z hz
      obtain ⟨ne,zo⟩ := mem_erase.mp hz
      obtain ⟨q,hq,zq⟩ := mem_biUnion.mp (cover zo)
      have nq : q ≠ {i,j} := by
        rintro rfl
        exact (show z ∉ ({i,j} : Points) by simp [ne,(numbered _ zo _ jX).ne.symm]) zq
      exact mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨nq,hq⟩,zq⟩
    · intro q hq
      obtain ⟨z,hz⟩ := meet _ (mem_erase.mp hq).2
      obtain ⟨zq,zX⟩ := mem_inter.mp hz
      exact ⟨z,mem_inter.mpr ⟨zq,mem_erase.mpr ⟨(away hq zq).2,zX⟩⟩⟩
    · rw [card_erase_of_mem hp,card_erase_of_mem oi]
      have := card_pos.mpr pos
      omega
    · exact fun _ hz _ hw => numbered _ (mem_erase.mp hz).2 _ (mem_erase.mp hw).2
    · refine ⟨?_,fun _ hq => m.size _ (mem_erase.mp hq).2,
        fun _ hq _ hr => m.sep (mem_erase.mp hq).2 (mem_erase.mp hr).2⟩
      intro q hq z hz
      obtain ⟨ni,nj⟩ := away hq hz
      exact mem_union.mpr ((mem_union.mp (m.sub _ (mem_erase.mp hq).2 hz)).imp
        (fun zo => mem_erase.mpr ⟨ni,zo⟩) (fun zx => mem_erase.mpr ⟨nj,zx⟩))

def usable (T X : Points) (G : Family) : Family :=
  (unused G T).filter (fun p => (p ∩ X).Nonempty)

theorem Candidate.build (m : Candidate T X G M) (sx : X ⊆ T)
    (numbered : ∀ i ∈ T \ X, ∀ j ∈ X, j < i) :
    Build (usable T X G) (T \ X) X M ∧ Hits (targets T G 8) M := by
  refine ⟨replay ?_ (fun p hp => mem_filter.mpr ⟨m.free hp,m.meet _ hp⟩)
    m.cover m.meet ?_ numbered,m.hits⟩
  · rw [sdiff_union_of_subset sx]
    exact m.pairs
  · have cnt := split_matching m.pairs m.meet m.cover
    have bal := card_filter_add_card_filter_not (s := M) (fun p => p ⊆ X)
    have count := m.count
    omega

end SevenRoutes

end A401266Lean
