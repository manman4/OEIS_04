import A401266Lean.LeavePath

/-! In order eleven, each length-two path in a saturated leave gives
a complete bipartite graph on the seven remaining points if alpha ≤ 5. -/

namespace A401266Lean
open Finset

variable {V : Points} {H : Family} {a b c d : ℕ}

theorem System.path_free (h : System V H) (hba : ({b,a} : Points) ∈ unused H V)
    (hab : a ≠ b) (hcb : c ≠ b) (hn : a ≠ c) : Free H {a,b,c} := by
  intro t ht hs
  have h3 : ({a,b,c} : Points).card = 3 :=
    card_eq_three.mpr ⟨_,_,_,hab,hn,hcb.symm,rfl⟩
  have he := eq_of_subset_of_card_le hs (by rw [h3,h.triple _ ht])
  exact (mem_filter.mp hba).2 _ ht (by
    rw [he]
    exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp)))

theorem System.path_extension (h : System V H) (hba : ({b,a} : Points) ∈ unused H V)
    (hbc : ({b,c} : Points) ∈ unused H V) (hab : a ≠ b) (hcb : c ≠ b)
    (hn : a ≠ c) (hd : insert d ({a,c} : Points) ∈ H)
    {x : ℕ} (hx : x ∈ V \ insert d ({a,b,c} : Points)) :
    Free H (insert x ({a,b,c} : Points)) := by
  rw [h.free_insert (Subset.refl ({a,b,c} : Points))]
  refine ⟨h.path_free hba hab hcb hn,?_⟩
  intro p hp _
  obtain ⟨hs,h2,ht⟩ := mem_row.mp hp
  have hb : b ∉ p := by
    intro hbp
    have hna : a ∉ p := fun ha => (mem_filter.mp hba).2 _ ht
      ((insert_subset hbp (singleton_subset_iff.mpr ha)).trans (subset_insert _ _))
    have hnc : c ∉ p := fun hc => (mem_filter.mp hbc).2 _ ht
      ((insert_subset hbp (singleton_subset_iff.mpr hc)).trans (subset_insert _ _))
    have hsub : p ⊆ {b} := by
      intro y hy
      have hy' := hs hy
      simp only [mem_insert,mem_singleton] at hy' ⊢
      grind only
    have hle := card_le_card hsub
    rw [h2,card_singleton] at hle
    omega
  have hsub : p ⊆ {a,c} := by
    intro y hy
    have hy' := hs hy
    simp only [mem_insert,mem_singleton] at hy' ⊢
    grind only
  have he := linear_iff_unique_pair.mp h.linear _ h2 _ ht _ hd (subset_insert _ _)
    (hsub.trans (subset_insert _ _))
  have hx' : x ∈ insert d ({a,c} : Points) := by rw [← he]; simp
  have hx'' := (mem_sdiff.mp hx).2
  simp only [mem_insert,mem_singleton] at hx' hx''
  tauto

theorem Saturated.eleven_cut (sat : Saturated V H) (h : System V H)
    (hv : V.card = 11) (ha : alpha V H ≤ 5) (hb : b ∈ V)
    (ha' : a ∈ Graph.adj (unused H V) V b) (hc' : c ∈ Graph.adj (unused H V) V b)
    (hn : a ≠ c) :
    ∃ d ∈ V \ ({a,b,c} : Points), insert d ({a,c} : Points) ∈ H ∧
      let W := V \ insert d ({a,b,c} : Points)
      W.card = 7 ∧ (residual H {a,b,c} W).card = 12 ∧
        Graph.CompleteBipartite W (residual H {a,b,c} W) 3 := by
  obtain ⟨d,hd,ht⟩ := sat.close_path h hb ha' hc' hn
  obtain ⟨⟨hab,hav⟩,hba⟩ := Graph.mem_adj.mp ha'
  obtain ⟨⟨hcb,hcv⟩,hbc⟩ := Graph.mem_adj.mp hc'
  let Q : Points := {a,b,c}
  let W := V \ insert d Q
  have hq : Q ⊆ V := insert_subset hav (insert_subset hb (singleton_subset_iff.mpr hcv))
  have h3 : Q.card = 3 := card_eq_three.mpr ⟨_,_,_,hab,hn,hcb.symm,rfl⟩
  have h7 : W.card = 7 := by
    unfold W
    rw [card_sdiff_of_subset (insert_subset (mem_sdiff.mp hd).1 hq),
      card_insert_of_notMem (mem_sdiff.mp hd).2,h3,hv]
  have hdis : Disjoint Q W := disjoint_sdiff_self_right.mono_left (subset_insert _ _)
  exact ⟨d,hd,ht,h7,h.residual_bipartite hq (sdiff_subset : W ⊆ V) hdis
    (h.path_free hba hab hcb hn) (by rw [h3]; exact ha)
    (fun _ hx => h.path_extension hba hbc hab hcb hn ht hx) (le_refl 3) h3 h7⟩

end A401266Lean
