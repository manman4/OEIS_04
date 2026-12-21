import A401266Lean.Padding

/-! Distinct representatives for three sets. -/
namespace A401266Lean
open Finset

variable {α : Type} [DecidableEq α] {A B C : Finset α}

theorem two_reps (ha : A.Nonempty) (hb : B.Nonempty) (hc : 2 ≤ (A ∪ B).card) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  by_contra! hn
  have sub : A ∪ B ⊆ {a} := by
    intro x hx
    apply mem_singleton.mpr
    rcases mem_union.mp hx with h|h
    · exact (hn x h b hb).trans (hn a ha b hb).symm
    · exact (hn a ha x h).symm
  have := card_le_card sub
  rw [card_singleton] at this
  omega

theorem three_reps (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (hab : 2 ≤ (A ∪ B).card) (hac : 2 ≤ (A ∪ C).card) (hbc : 2 ≤ (B ∪ C).card)
    (hall : 3 ≤ (A ∪ B ∪ C).card) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a,ha,b,hb,ab⟩ := two_reps ha hb hab
  obtain ⟨c,hc⟩ := hc
  have extra {X : Finset α} (n : ℕ) (h : n ≤ X.card) (Y : Finset α) (hy : Y.card < n) :
      ∃ x ∈ X, x ∉ Y := by
    by_contra! hn
    have := card_le_card (show X ⊆ Y from fun x hx => hn x hx)
    omega
  obtain ⟨d,hd,hn⟩ := extra 3 hall {a,b} (by rw [card_eq_two.mpr ⟨_,_,ab,rfl⟩]; decide)
  simp only [mem_union,mem_insert,mem_singleton,not_or] at hd hn
  by_cases ca : c = a
  · subst c
    rcases hd with (da|db)|dc
    · exact ⟨d,da,b,hb,a,hc,hn.2,hn.1,ab.symm⟩
    · obtain ⟨z,hz,hza⟩ := extra 2 hac {a} (by simp)
      simp only [mem_union,mem_singleton] at hz hza
      rcases hz with za|zc
      · by_cases zd : z = d
        · exact ⟨d,zd ▸ za,b,hb,a,hc,hn.2,hn.1,ab.symm⟩
        exact ⟨z,za,d,db,a,hc,zd,hza,hn.1⟩
      · by_cases zd : z = d
        · exact ⟨a,ha,b,hb,d,zd ▸ zc,ab,Ne.symm hn.1,Ne.symm hn.2⟩
        exact ⟨a,ha,d,db,z,zc,Ne.symm hn.1,Ne.symm hza,Ne.symm zd⟩
    · exact ⟨a,ha,b,hb,d,dc,ab,Ne.symm hn.1,Ne.symm hn.2⟩
  by_cases cb : c = b
  · subst c
    rcases hd with (da|db)|dc
    · obtain ⟨z,hz,hzb⟩ := extra 2 hbc {b} (by simp)
      simp only [mem_union,mem_singleton] at hz hzb
      rcases hz with zb|zc
      · by_cases zd : z = d
        · exact ⟨a,ha,d,zd ▸ zb,b,hc,Ne.symm hn.1,ab,hn.2⟩
        exact ⟨d,da,z,zb,b,hc,Ne.symm zd,hn.2,hzb⟩
      · by_cases zd : z = d
        · exact ⟨a,ha,b,hb,d,zd ▸ zc,ab,Ne.symm hn.1,Ne.symm hn.2⟩
        exact ⟨d,da,b,hb,z,zc,hn.2,Ne.symm zd,Ne.symm hzb⟩
    · exact ⟨a,ha,d,db,b,hc,Ne.symm hn.1,ab,hn.2⟩
    · exact ⟨a,ha,b,hb,d,dc,ab,Ne.symm hn.1,Ne.symm hn.2⟩
  exact ⟨a,ha,b,hb,c,hc,ab,Ne.symm ca,Ne.symm cb⟩

end A401266Lean
