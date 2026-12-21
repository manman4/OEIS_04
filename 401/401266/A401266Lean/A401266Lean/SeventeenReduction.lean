import A401266Lean.RenamePacking

/-! Logical interface to the two finite tests. The filtered search may reject
candidates only after the stated necessary conditions have been applied. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace Layers
open RowSearch

def enough (V : Points) (H : Family) (n : ℕ) : Prop :=
  ∀ T ∈ targets V H 8, n ≤ (unused H T).card

def SmallTest (b : Policy) : Prop :=
  ∀ V H, Built b V H → V.card = 17 → H.card ≤ 27 → ¬Pack V H 8 6

def LargeTest (b : Policy) : Prop :=
  ∀ S B, Built b S B → S.card = 16 → 20 ≤ B.card → B.card ≤ 22 → enough S B 6 →
    ∀ x, x ∉ S → ∀ M, Emits b true (unused B S) (targets S B 8) (28 - B.card) M →
      enough (insert x S) (restore B M x) 5 →
      Pack (insert x S) (restore B M x) 8 5 → ¬Pack (insert x S) (restore B M x) 8 6

theorem test_one {b : Policy} (hs : SmallTest b) : TestOne := by
  intro V H h hv ha hc
  exact hs V H (generate b h ha (by omega) hv.le (by rw [hv]; exact hc)) hv hc

theorem test_two {b : Policy} (hl : LargeTest b) : TestTwo := by
  rintro V H h hv ha hc ⟨x,hx,hd⟩ hp
  obtain ⟨hs,lo,hi,built,out⟩ := shared_layer b h hv ha hc hx hd
  have seven := hp.delete h ha hx
  have holes : enough (V.erase x) (restrict H (V.erase x)) 6 :=
    fun _ ht => le_trans (by decide : 6 ≤ 7) (seven.holes ht)
  have hn := hl _ _ built hs lo hi holes x (notMem_erase _ _) _ out
  rw [insert_erase hx,h.recover] at hn
  exact hn (fun _ ht => le_trans (by decide : 5 ≤ 6) (hp.holes ht))
    (hp.weaken (by decide)) hp

theorem reduction {b : Policy} (hs : SmallTest b) (hl : LargeTest b)
    (h : System V H) (hv : V.card = 23) (ha : alpha V H ≤ 8) :
    Min17 V H ∧ (∀ T ⊆ V, T.card = 16 → 22 ≤ (restrict H T).card) ∧
      79 ≤ H.card ∧ H.card ≤ 83 := by
  have hb := h.min17 hv ha (test_one hs) (test_two hl)
  exact ⟨hb,fun _ ht hc => h.min16 hv hb ht hc,h.range23 hv (fun S hS he => (hb S hS he).1)⟩

end Layers

end A401266Lean
