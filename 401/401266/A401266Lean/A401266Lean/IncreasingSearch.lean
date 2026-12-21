import A401266Lean.NineColumns

/-! A search state keeps individual extensions of the current independent set. After choosing x, only triples containing x and the next candidate can give new exclusions. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace IncreasingSearch

variable {S A W : Points} {z : ℕ} {k : ℕ}

def Valid (H : Family) (S A : Points) : Prop :=
  Free H S ∧ ∀ z ∈ A, z ∉ S ∧ Free H (insert z S)

def rest (H : Family) (S A : Points) (x : ℕ) : Points :=
  A.filter fun z => x < z ∧ ∀ y ∈ S, ({x,y,z} : Points) ∉ H

theorem pair_test (h : System V H) (fx : Free H (insert x S))
    (fz : Free H (insert z S)) :
    Free H (insert z (insert x S)) ↔ ∀ y ∈ S, ({x,y,z} : Points) ∉ H := by
  constructor
  · intro ok y ys t
    exact ok _ t (by simp [insert_subset_iff,ys])
  · intro ok t ht st
    have xt : x ∈ t := by
      by_contra nx
      apply fz t ht
      intro i hi
      have := st hi
      simp only [mem_insert] at this ⊢
      grind
    have zt : z ∈ t := by
      by_contra nz
      exact fx t ht (fun i hi => (mem_insert.mp (st hi)).resolve_left
        (by rintro rfl; exact nz hi))
    obtain ⟨y,yt,other⟩ := not_subset.mp (show ¬ t ⊆ ({x,z} : Points) from by
      intro sub
      have lim := card_le_card sub
      have up := card_insert_le x ({z} : Points)
      rw [card_singleton] at up
      rw [h.triple _ ht] at lim
      omega)
    simp only [mem_insert,mem_singleton,not_or] at other
    have ys : y ∈ S := by simpa [other.1,other.2] using st yt
    have xz : x ≠ z := by
      rintro rfl
      exact fx t ht (by simpa using st)
    have eq : ({x,y,z} : Points) = t := eq_of_subset_of_card_le
      (insert_subset xt (insert_subset yt (singleton_subset_iff.mpr zt)))
      (by rw [h.triple _ ht,card_eq_three.mpr ⟨_,_,_,Ne.symm other.1,xz,other.2,rfl⟩])
    exact ok y ys (eq.symm ▸ ht)

theorem Valid.step (g : Valid H S A) (h : System V H) (xa : x ∈ A) :
    Valid H (insert x S) (rest H S A x) := by
  have fx := (g.2 _ xa).2
  refine ⟨fx,?_⟩
  intro z hz
  obtain ⟨za,lt,ok⟩ := mem_filter.mp hz
  obtain ⟨ns,fz⟩ := g.2 _ za
  exact ⟨by simp [ns,lt.ne.symm],(pair_test h fx fz).mpr ok⟩

theorem valid_start (h : System V H) : Valid H ∅ V := by
  exact ⟨h.small_free (by simp),fun _ _ => ⟨by simp,h.small_free (by simp)⟩⟩

theorem size_limit (sw : S ⊆ W) (wa : W \ S ⊆ A) :
    W.card ≤ S.card + A.card := by
  have sub := card_le_card wa
  rw [card_sdiff_of_subset sw] at sub
  omega

theorem no_improvement (sw : S ⊆ W) (wa : W \ S ⊆ A)
    (stop : S.card + A.card ≤ k) : W.card ≤ k := (size_limit sw wa).trans stop

theorem too_few (sw : S ⊆ W) (wa : W \ S ⊆ A) (stop : A.card < k) :
    W.card < S.card + k := lt_of_le_of_lt (size_limit sw wa) (Nat.add_lt_add_left stop _)

end IncreasingSearch

end A401266Lean
