import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-! Partial Steiner triple systems on finite sets of natural-number labels.
The ground set is explicit, so it may include isolated points. -/

namespace A401266Lean

open Finset
open scoped Classical

abbrev Points := Finset ℕ
abbrev Family := Finset Points

structure System (V : Points) (H : Family) : Prop where
  inside : ∀ t ∈ H, t ⊆ V
  triple : ∀ t ∈ H, t.card = 3
  linear : ∀ t ∈ H, ∀ u ∈ H, t ≠ u → (t ∩ u).card ≤ 1

def Free (H : Family) (s : Points) : Prop := ∀ t ∈ H, ¬ t ⊆ s

def restrict (H : Family) (s : Points) : Family := H.filter (· ⊆ s)

variable {V W s t u : Points} {H : Family} {n k : ℕ}

theorem linear_iff_unique_pair :
    (∀ t ∈ H, ∀ u ∈ H, t ≠ u → (t ∩ u).card ≤ 1) ↔
    ∀ p : Points, p.card = 2 → ∀ t ∈ H, ∀ u ∈ H, p ⊆ t → p ⊆ u → t = u := by
  constructor
  · intro h p hp t ht u hu hpt hpu
    by_contra hne
    have := card_le_card (subset_inter hpt hpu)
    have := h t ht u hu hne
    omega
  · intro h t ht u hu hne
    by_contra! hc
    obtain ⟨p, hp, he⟩ := exists_subset_card_eq (s := t ∩ u) (n := 2) hc
    exact hne (h p he t ht u hu (hp.trans inter_subset_left) (hp.trans inter_subset_right))

theorem Free.subset (h : Free H s) (ht : t ⊆ s) : Free H t :=
  fun e he het => h e he (het.trans ht)

theorem System.small_free (h : System V H) (hs : s.card ≤ 2) : Free H s := by
  intro e he hes
  have := card_le_card hes
  have := h.triple e he
  omega

@[simp] theorem mem_restrict : t ∈ restrict H W ↔ t ∈ H ∧ t ⊆ W := mem_filter

theorem System.restrictTo (h : System V H) (W : Points) : System W (restrict H W) where
  inside _ he := (mem_restrict.mp he).2
  triple e he := h.triple e (mem_restrict.mp he).1
  linear e he d hd := h.linear e (mem_restrict.mp he).1 d (mem_restrict.mp hd).1

theorem free_restrict (hs : s ⊆ W) : Free (restrict H W) s ↔ Free H s := by
  constructor
  · exact fun h e he hes => h e (mem_restrict.mpr ⟨he, hes.trans hs⟩) hes
  · exact fun h e he => h e (mem_restrict.mp he).1

noncomputable def alpha (V : Points) (H : Family) : ℕ :=
  (V.powerset.filter (Free H)).sup card

theorem le_alpha (hs : s ⊆ V) (hf : Free H s) : s.card ≤ alpha V H :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hs, hf⟩)

theorem alpha_le : alpha V H ≤ k ↔ ∀ s ⊆ V, Free H s → s.card ≤ k := by
  constructor
  · exact fun h s hs hf => (le_alpha hs hf).trans h
  · intro h
    apply Finset.sup_le
    intro s hs
    obtain ⟨hs', hf⟩ := mem_filter.mp hs
    exact h s (mem_powerset.mp hs') hf

theorem alpha_attained (h : System V H) :
    ∃ s ⊆ V, Free H s ∧ s.card = alpha V H := by
  have hn : (V.powerset.filter (Free H)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), h.small_free (by simp)⟩⟩
  obtain ⟨s, hs, hm⟩ := exists_max_image _ card hn
  obtain ⟨hp, hf⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp hp
  exact ⟨s, hsub, hf, le_antisymm (le_alpha hsub hf)
    (alpha_le.mpr fun t ht hf' => hm t (mem_filter.mpr ⟨mem_powerset.mpr ht, hf'⟩))⟩

theorem le_alpha_iff (h : System V H) :
    k ≤ alpha V H ↔ ∃ s ⊆ V, Free H s ∧ s.card = k := by
  constructor
  · intro hk
    obtain ⟨s, hs, hf, he⟩ := alpha_attained h
    obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (he.symm ▸ hk : k ≤ s.card)
    exact ⟨t, ht.trans hs, hf.subset ht, hc⟩
  · rintro ⟨s, hs, hf, rfl⟩
    exact le_alpha hs hf

theorem alpha_restrict_le (h : W ⊆ V) : alpha W (restrict H W) ≤ alpha V H :=
  alpha_le.mpr fun _ hs hf => le_alpha (hs.trans h) ((free_restrict hs).mp hf)

theorem alpha_insert (h : System V H) {x : ℕ} (hx : x ∉ V) :
    alpha (insert x V) H = alpha V H + 1 := by
  apply le_antisymm
  · refine alpha_le.mpr ?_
    intro s hs hf
    have hsub : s.erase x ⊆ V := by
      intro y hy
      exact (mem_insert.mp (hs (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    have ha := le_alpha hsub (hf.subset (erase_subset _ _))
    have := card_le_card (show s ⊆ insert x (s.erase x) from by
      intro y hy
      by_cases he : y = x
      · exact mem_insert.mpr (.inl he)
      · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨he, hy⟩)))
    rw [card_insert_of_notMem (notMem_erase _ _)] at this
    omega
  · obtain ⟨s, hs, hf, hc⟩ := alpha_attained h
    have hf' : Free H (insert x s) := by
      intro t ht hsub
      apply hf t ht
      intro y hy
      exact (mem_insert.mp (hsub hy)).resolve_left fun he => hx (he ▸ h.inside t ht hy)
    have hh := le_alpha (insert_subset_insert x hs) hf'
    rwa [card_insert_of_notMem (fun hx' => hx (hs hx')), hc] at hh

def Attains (n k : ℕ) : Prop := ∃ V H, System V H ∧ V.card = n ∧ alpha V H = k

theorem exists_attains (n : ℕ) : ∃ k, Attains n k :=
  ⟨_, range n, ∅, ⟨by simp, by simp, by simp⟩, card_range n, rfl⟩

/-- Minimum independence number over all systems of order n. -/
noncomputable def f (n : ℕ) : ℕ := Nat.find (exists_attains n)

theorem f_attained (n : ℕ) : Attains n (f n) := Nat.find_spec (exists_attains n)

theorem f_le_alpha (h : System V H) : f V.card ≤ alpha V H :=
  Nat.find_min' (exists_attains V.card) ⟨V, H, h, rfl, rfl⟩

theorem le_f_iff : k ≤ f n ↔ ∀ V H, System V H → V.card = n → k ≤ alpha V H := by
  constructor
  · rintro hk V H h rfl
    exact hk.trans (f_le_alpha h)
  · intro h
    obtain ⟨V, H, hV, hc, he⟩ := f_attained n
    exact he ▸ h V H hV hc

theorem f_mono : Monotone f := by
  intro m n hmn
  obtain ⟨V, H, h, hc, he⟩ := f_attained n
  obtain ⟨W, hw, hwc⟩ := exists_subset_card_eq (hmn.trans hc.ge)
  exact hwc ▸ (f_le_alpha (h.restrictTo W)).trans ((alpha_restrict_le hw).trans he.le)

theorem f_step (n : ℕ) : f (n+1) ≤ f n + 1 := by
  obtain ⟨V, H, h, hc, he⟩ := f_attained n
  let x := V.sup id + 1
  have hx : x ∉ V := fun hv => (Nat.not_succ_le_self _) (le_sup (f := id) hv)
  have hi : System (insert x V) H :=
    ⟨fun t ht => (h.inside t ht).trans (subset_insert _ _), h.triple, h.linear⟩
  have hh := f_le_alpha hi
  rwa [card_insert_of_notMem hx, alpha_insert h hx, hc, he] at hh

end A401266Lean
