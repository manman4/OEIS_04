import A404152Lean.Scaling
import Mathlib.Data.Int.Interval

/-! Upper witnesses and the sign symmetry. -/
namespace A404152Lean
open Finset

variable {A B P : Finset ℤ} {k : ℕ}

def witness (P : Finset ℤ) := insert (0 : ℤ) (P ∪ scale (-1) P)

theorem witness_card (p : Positive P) : (witness P).card = 2 * P.card + 1 := by
  have neg : ∀ x ∈ scale (-1) P, x < 0 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simpa using p y hy
  have dis : Disjoint P (scale (-1) P) :=
    disjoint_left.mpr fun x a b => (p x a).not_ge (neg x b).le
  have nz : (0:ℤ) ∉ P ∪ scale (-1) P := by
    intro i
    exact (mem_union.mp i).elim (fun t => (p 0 t).false) (fun t => (neg 0 t).false)
  rw [witness, card_insert_of_notMem nz,card_union_of_disjoint dis,scale_card (by decide)]
  omega

theorem Good.no_zero (g : Good B) (b : 2 ≤ B.card) : (0:ℤ) ∉ B := by
  intro z
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
    (s := {0}) (t := B) (by simp; omega)
  have ne : (0:ℤ) ≠ y := (show y ≠ 0 by simpa using ny).symm
  have e := g (S := {y}) (T := {0,y}) (by simp [hy]) (by simp [insert_subset_iff,hy,z])
    (by simp) (by simp) (by simp [ne])
  simp [ne] at e

theorem Good.no_pair (g : Good B) (b : 3 ≤ B.card) {x : ℤ}
    (u : x ∈ B) (v : -x ∈ B) : False := by
  have nz : x ≠ 0 := fun e => g.no_zero (by omega) (e ▸ u)
  have ne : x ≠ -x := by omega
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
    (s := {x,-x}) (t := B) (by simp [ne]; omega)
  simp at ny
  have e := g (S := {y}) (T := {x,-x,y}) (by simp [hy]) (by simp [insert_subset_iff,hy,u,v])
    (by simp) (by simp) (by simp [ne,Ne.symm ny.1,Ne.symm ny.2])
  simp [ne,Ne.symm ny.1,Ne.symm ny.2] at e

theorem Good.abs_inj (g : Good B) (b : 3 ≤ B.card) :
    Set.InjOn (fun x : ℤ => |x|) B := by
  intro x hx y hy e
  rcases abs_eq_abs.mp e with eq | eq
  · exact eq
  · exact (g.no_pair b hy (eq ▸ hx)).elim

theorem Good.abs_subset (g : Good B) (b : 3 ≤ B.card)
    (p : Positive P) (s : B ⊆ witness P) : B.image (fun x => |x|) ⊆ P := by
  intro y i
  obtain ⟨x,hx,rfl⟩ := mem_image.mp i
  rcases mem_insert.mp (s hx) with rfl | j
  · exact (g.no_zero (by omega) hx).elim
  rcases mem_union.mp j with u | u
  · rwa [abs_of_pos (p x u)]
  obtain ⟨a,ha,rfl⟩ := mem_image.mp u
  simpa [abs_of_pos (p a ha)] using ha

def signAt (N : Finset ℤ) (x : ℤ) : ℤ := if x ∈ N then -x else x

def signed (S N : Finset ℤ) : Finset ℤ := S.image (signAt N)

theorem sign_abs (N : Finset ℤ) {x : ℤ} (hx : 0 < x) : |signAt N x| = x := by
  unfold signAt
  split <;> simp [abs_of_pos hx]

theorem sign_inj (p : Positive A) (N : Finset ℤ) : Set.InjOn (signAt N) A := by
  intro x hx y hy eq
  exact (sign_abs N (p x hx)).symm.trans ((congrArg abs eq).trans (sign_abs N (p y hy)))

theorem Good.signs (g : Good B) (b : 3 ≤ B.card) :
    ∃ N ∈ (B.image (fun x => |x|)).powerset, signed (B.image (fun x => |x|)) N = B := by
  let S := B.image (fun x => |x|)
  let N := S.filter (fun x => -x ∈ B)
  refine ⟨N,mem_powerset.mpr (filter_subset _ _),?_⟩
  have key : ∀ x ∈ B, signAt N |x| = x := by
    intro x hx
    have i : |x| ∈ S := mem_image_of_mem _ hx
    by_cases h : 0 ≤ x
    · have u : -x ∉ B := g.no_pair b hx
      simp [signAt,N,abs_of_nonneg h,u]
    · have j : -|x| ∈ B := by simpa [abs_of_neg (by omega : x < 0)] using hx
      rw [signAt,if_pos (mem_filter.mpr ⟨i,j⟩),abs_of_neg (by omega : x < 0),neg_neg]
  unfold signed
  rw [image_image]
  exact (image_congr (g := id) key).trans image_id

theorem Good.reflect (g : Good B) (b : 3 ≤ B.card) {x : ℤ}
    (_i : x ∈ B.image (fun y => |y|)) :
    ∃ N ∈ (B.image (fun y => |y|)).powerset, x ∉ N ∧
      Good (signed (B.image (fun y => |y|)) N) := by
  obtain ⟨N,s,e⟩ := g.signs b
  let S := B.image (fun y => |y|)
  by_cases j : x ∈ N
  · refine ⟨S \ N,mem_powerset.mpr sdiff_subset,by simp [j],?_⟩
    have eq : signed S (S \ N) = scale (-1) (signed S N) := by
      unfold signed scale
      rw [image_image (s := S) (f := signAt N)]
      apply image_congr
      intro y hy
      change y ∈ S at hy
      by_cases t : y ∈ N <;> simp [signAt,hy,t]
    change Good (signed S (S \ N))
    rw [eq,scale_good (by decide),show signed S N = B from e]
    exact g
  · exact ⟨N,s,j,e.symm ▸ g⟩

/-- A proper support of odd size with a signed zero sum, before choosing signs. -/
def OddCut (S : Finset ℤ) : Prop :=
  ∃ T ∈ S.powerset, T ≠ S ∧ T.card % 2 = 1 ∧
    ∃ L ∈ T.powerset, T.sum (signAt L) = 0

theorem odd_cut_sound (p : Positive A) (cut : OddCut A) (N : Finset ℤ) :
    ¬ Good (signed A N) := by
  rintro g
  obtain ⟨T,t,ne,odd,L,_,e⟩ := cut
  have sub := mem_powerset.mp t
  obtain ⟨x,hx,nx⟩ := exists_of_ssubset (show T ⊂ A from
    ⟨sub,fun r => ne (Subset.antisymm sub r)⟩)
  let f := signAt N
  let q := fun a => (a ∈ L ↔ a ∈ N)
  let U := T.filter q
  let V := T.filter (fun a => ¬ q a)
  have us : U ⊆ A := (filter_subset _ _).trans sub
  have vs : V ⊆ A := (filter_subset _ _).trans sub
  have inj : Set.InjOn f A := sign_inj p N
  have hsum : U.sum f = V.sum f := by
    have hu : U.sum (signAt L) = U.sum f := by
      apply sum_congr rfl
      intro y i
      have h : y ∈ L ↔ y ∈ N := (mem_filter.mp i).2
      simp [signAt,f,h]
    have hv : V.sum (signAt L) = -(V.sum f) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro y i
      have h : ¬ (y ∈ L ↔ y ∈ N) := (mem_filter.mp i).2
      by_cases a : y ∈ L <;> by_cases b : y ∈ N <;> simp [a,b,signAt] at h ⊢
    have eq : U.sum (signAt L) + V.sum (signAt L) = 0 :=
      (sum_filter_add_sum_filter_not T q (signAt L)).trans e
    rw [hu,hv] at eq
    omega
  have iU : insert x U ⊆ A := insert_subset_iff.mpr ⟨hx,us⟩
  have iV : insert x V ⊆ A := insert_subset_iff.mpr ⟨hx,vs⟩
  have xu : x ∉ U := fun i => nx (mem_filter.mp i).1
  have xv : x ∉ V := fun i => nx (mem_filter.mp i).1
  have hu := inj.mono (show (↑(insert x U) : Set ℤ) ⊆ A from iU)
  have hv := inj.mono (show (↑(insert x V) : Set ℤ) ⊆ A from iV)
  have c := g (S := (insert x U).image f) (T := (insert x V).image f)
    (image_subset_image iU) (image_subset_image iV)
    ((insert_nonempty _ _).image _) ((insert_nonempty _ _).image _)
    (by rw [sum_image hu,sum_image hv]; simp [sum_insert xu,sum_insert xv,hsum])
  rw [card_image_iff.mpr hu,card_image_iff.mpr hv,card_insert_of_notMem xu,
    card_insert_of_notMem xv] at c
  have add : U.card + V.card = T.card := card_filter_add_card_filter_not q
  omega



/-- The finite test on a positive witness. Only the least absolute value
is required to carry a positive sign. -/
def UpperTest (P : Finset ℤ) (k : ℕ) : Prop :=
  ∀ S ∈ P.powersetCard k, ∀ u : S.Nonempty, OddCut S ∨
    ∀ N ∈ S.powerset, S.min' u ∉ N → ¬ Good (signed S N)

theorem upper_sound (p : Positive P) (hk : 3 ≤ k) (t : UpperTest P k) :
    h (2*P.card+1) < k := by
  apply witness_bound (witness_card p)
  rintro ⟨B,s,e,g⟩
  have b : 3 ≤ B.card := by omega
  let S := B.image (fun x => |x|)
  have sub : S ⊆ P := g.abs_subset b p s
  have c : S.card = k := (card_image_iff.mpr (g.abs_inj b)).trans e
  have u : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨N,n,m,j⟩ := g.reflect b (min'_mem S u)
  rcases t S (mem_powersetCard.mpr ⟨sub,c⟩) u with cut | fail
  · exact odd_cut_sound (A := S) (fun _ i => p _ (sub i)) cut N j
  · exact fail N n m j

theorem h_five : h 5 ≤ 2 := by
  let P : Finset ℤ := {1,2}
  have t : UpperTest P 3 := by
    intro S i
    obtain ⟨s,c⟩ := mem_powersetCard.mp i
    have v := card_le_card s
    rw [c,show P.card = 2 by decide] at v
    omega
  exact Nat.le_of_lt_succ (upper_sound (P := P) (by simp [P,Positive]) (by decide) t)

end A404152Lean
