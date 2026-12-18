import A403799Lean.Pasch
import Mathlib.Data.Finset.Max

/-! Existence of orders for canonicalize_sts15. Labels are assigned by
swapping two still unused positions. The prefix already fixed by the DFS
continues to satisfy both its score and closure restrictions. -/
namespace A403799
open Finset

def ThirdUnique (P : Blocks 15) : Prop :=
  ∀ a b c d : Fin 15, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d →
    ({a,b,c} : Finset (Fin 15)) ∈ P → ({a,b,d} : Finset (Fin 15)) ∈ P → c = d

lemma map_triple (p : Lab) {P : Blocks 15} {a b w : Fin 15}
    (h : ({a,b,w} : Finset (Fin 15)) ∈ P) :
    ({p a,p b,p w} : Finset (Fin 15)) ∈ relabel p P := by
  simpa [relabel,transport] using mem_image_of_mem (transport p) h

lemma third_relabel (p : Lab) {P} (h : ThirdUnique P) : ThirdUnique (relabel p P) := by
  intro a b c d ab ac bc ad bd x y
  have u := map_triple p.symm x
  have v := map_triple p.symm y
  rw [relabel_undo] at u v
  exact p.symm.injective (h _ _ _ _ (p.symm.injective.ne ab) (p.symm.injective.ne ac)
    (p.symm.injective.ne bc) (p.symm.injective.ne ad) (p.symm.injective.ne bd) u v)

def ForcedPoint (P : Blocks 15) (i w : Fin 15) : Prop :=
  ∃ a b : Fin 15, a < b ∧ b < i ∧ i ≤ w ∧ ({a,b,w} : Finset (Fin 15)) ∈ P ∧
    ∀ x y z : Fin 15, x < y → y < i → i ≤ z → ({x,y,z} : Finset (Fin 15)) ∈ P →
      a < x ∨ (a = x ∧ b ≤ y)

lemma forced_unique {P i w z} (u : ThirdUnique P) (hw : ForcedPoint P i w)
    (hz : ForcedPoint P i z) : w = z := by
  obtain ⟨a,b,ab,bi,iw,h,first⟩ := hw
  obtain ⟨x,y,xy,yi,iz,g,other⟩ := hz
  have e := first x y z xy yi iz g
  have f := other a b w ab bi iw h
  have ax : a = x := by omega
  have by' : b = y := by omega
  subst x; subst y
  exact u _ _ _ _ ab.ne (by omega) (by omega) (by omega) (by omega) h g

def PrefixOrder (P : Blocks 15) (k : ℕ) : Prop :=
  ∀ i : Fin 15, i.val < k →
    (i.val < 2 → ∀ j, i ≤ j → paschScore P i ≤ paschScore P j) ∧
    (∀ w, ForcedPoint P i w → w = i)

lemma swap_forced {P : Blocks 15} {i j v w : Fin 15} (ij : i ≤ j) (jv : j ≤ v)
    (h : ForcedPoint (relabel (Equiv.swap j v) P) i w) :
    ForcedPoint P i (Equiv.swap j v w) := by
  let p := Equiv.swap j v
  have fix (x : Fin 15) (lt : x < i) : p x = x :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have ge (x : Fin 15) (hx : i ≤ x) : i ≤ p x := by
    by_contra! bad
    have eq := fix _ bad
    rw [show p (p x) = x from Equiv.swap_apply_self ..] at eq
    exact bad.not_ge (eq ▸ hx)
  obtain ⟨a,b,ab,bi,iw,e,first⟩ := h
  have back := map_triple (Equiv.swap j v).symm e
  rw [relabel_undo] at back
  change ({p a,p b,p w} : Finset (Fin 15)) ∈ P at back
  rw [fix a (lt_trans ab bi),fix b bi] at back
  refine ⟨a,b,ab,bi,ge w iw,back,?_⟩
  intro x y z xy yi iz hit
  have forward := map_triple p hit
  rw [fix x (lt_trans xy yi),fix y yi] at forward
  exact first _ _ _ xy yi (ge z iz) forward

lemma prefix_step {P : Blocks 15} (u : ThirdUnique P) (j : Fin 15)
    (h : PrefixOrder P j.val) :
    ∃ p : Lab, PrefixOrder (relabel p P) (j.val+1) := by
  classical
  have choice : ∃ v, j ≤ v ∧
      (j.val < 2 → ∀ x, j ≤ x → paschScore P v ≤ paschScore P x) ∧
      (∀ w, ForcedPoint P j w → w = v) := by
    by_cases forced : ∃ w, ForcedPoint P j w
    · obtain ⟨v,hv⟩ := forced
      obtain ⟨a,b,ab,bj,jv,last⟩ := hv
      refine ⟨v,jv,by omega,?_⟩
      exact fun w hw => forced_unique u hw ⟨a,b,ab,bj,jv,last⟩
    · obtain ⟨v,hv,minimal⟩ := exists_min_image (univ.filter (j ≤ ·)) (paschScore P)
        ⟨j,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
      exact ⟨v,(mem_filter.mp hv).2,fun _ x le => minimal x (mem_filter.mpr ⟨mem_univ _,le⟩),
        fun w hw => (forced ⟨w,hw⟩).elim⟩
  obtain ⟨v,jv,score,forced⟩ := choice
  let p := Equiv.swap j v
  refine ⟨p,?_⟩
  intro i bound
  have ij : i ≤ j := by omega
  have ge (x : Fin 15) (hx : i ≤ x) : i ≤ p x := by
    by_cases a : x = j
    · simpa [p,a] using ij.trans jv
    by_cases b : x = v
    · simpa [p,b] using ij
    rw [show p x = x from Equiv.swap_apply_of_ne_of_ne a b]
    exact hx
  have ps (x) : paschScore (relabel p P) x = paschScore P (p x) := by
    simpa [p] using pasch_invariant p P (p x)
  constructor
  · intro small x ix
    rw [ps,ps]
    rcases ij.eq_or_lt with rfl|lt
    · rw [show p i = v from Equiv.swap_apply_left ..]
      exact score small _ (ge x ix)
    · rw [show p i = i from Equiv.swap_apply_of_ne_of_ne lt.ne (by omega)]
      exact (h i lt).1 small _ (ge x ix)
  · intro w hit
    have e := swap_forced ij jv hit
    apply p.injective
    rcases ij.eq_or_lt with rfl|lt
    · exact (forced _ e).trans (Equiv.swap_apply_left ..).symm
    · exact ((h i lt).2 _ e).trans (show p i = i from
        Equiv.swap_apply_of_ne_of_ne lt.ne (by omega)).symm

theorem ordered_copy {P} (u : ThirdUnique P) : ∃ Q ∈ copies P, stsOrder Q := by
  have build (k : ℕ) (hk : k ≤ 15) : ∃ p : Lab, PrefixOrder (relabel p P) k := by
    induction k with
    | zero => exact ⟨Equiv.refl _,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨p,hp⟩ := ih (by omega)
      obtain ⟨q,hq⟩ := prefix_step (third_relabel p u) ⟨k,hk⟩ hp
      exact ⟨p.trans q,by rw [relabel_trans]; exact hq⟩
  obtain ⟨p,ok⟩ := build 15 le_rfl
  exact ⟨_,mem_image.mpr ⟨p,mem_univ _,rfl⟩,fun i => (ok i i.isLt).1,
    fun i a b w ab bi iw hit first => (ok i i.isLt).2 w ⟨a,b,ab,bi,iw,hit,first⟩⟩
end A403799
