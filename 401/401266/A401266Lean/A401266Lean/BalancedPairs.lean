import A401266Lean.PairRules

/-! A balanced simultaneous transversal by deleting one pair and orienting it on return. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace PairRule
variable {R S : RelationOnPoints} {A B : Points} (h : PairRule V R)
include h

theorem orient (hx : x ∈ V) (hy : y ∈ V) (ha : A ⊆ V) (hb : B ⊆ V)
    (dis : Disjoint A B) (sa : avoids (shortcut R x y) A) (sb : avoids (shortcut R x y) B) :
    (avoids R (insert x A) ∧ avoids R (insert y B)) ∨
    (avoids R (insert x B) ∧ avoids R (insert y A)) := by
  have aa : avoids R A := fun a ma b mb e => sa a ma b mb (Or.inl e)
  have ab : avoids R B := fun a ma b mb e => sb a ma b mb (Or.inl e)
  have unique (z : ℕ) (hz : z ∈ V) (a : ℕ) (ma : a ∈ A) (ea : R a z)
      (b : ℕ) (mb : b ∈ B) (eb : R b z) : False := by
    have eq := h.uniq _ hz _ (ha ma) _ (hb mb) (h.sym _ (ha ma) _ hz ea)
      (h.sym _ (hb mb) _ hz eb)
    exact disjoint_left.mp dis ma (eq.symm ▸ mb)
  by_cases ax : ∃ a ∈ A, R a x
  · obtain ⟨a,ma,ea⟩ := ax
    right
    refine ⟨h.extend hx hb ab ?_,h.extend hy ha aa ?_⟩
    · rintro ⟨b,mb,eb⟩
      exact unique x hx a ma ea b mb eb
    · rintro ⟨b,mb,eb⟩
      exact sa _ ma _ mb (Or.inr (Or.inl ⟨ea,eb⟩))
  by_cases by' : ∃ b ∈ B, R b y
  · obtain ⟨b,mb,eb⟩ := by'
    right
    refine ⟨h.extend hx hb ab ?_,h.extend hy ha aa ?_⟩
    · rintro ⟨a,ma,ea⟩
      exact sb _ ma _ mb (Or.inr (Or.inl ⟨ea,eb⟩))
    · rintro ⟨a,ma,ea⟩
      exact unique y hy a ma ea b mb eb
  exact Or.inl ⟨h.extend hx ha aa ax,h.extend hy hb ab by'⟩

theorem balanced (total : ∀ z ∈ V, ∃ w ∈ V, R z w) (g : PairRule V S) :
    ∃ A B : Points, A ∪ B = V ∧ Disjoint A B ∧ A.card = B.card ∧
      avoids R A ∧ avoids R B ∧ avoids S A ∧ avoids S B := by
  induction V using Finset.strongInductionOn generalizing S with
  | _ V ih =>
    by_cases e : V = ∅
    · exact ⟨∅,∅,by simp [e],by simp,rfl,by simp [avoids],by simp [avoids],
        by simp [avoids],by simp [avoids]⟩
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr e
    obtain ⟨b,hb,edge⟩ := total a ha
    have ne : a ≠ b := fun he => h.loop a ha (he.symm ▸ edge)
    let W := (V.erase a).erase b
    have sub : W ⊆ V := (erase_subset _ _).trans (erase_subset _ _)
    have na : a ∉ W := fun hm => notMem_erase _ _ (mem_erase.mp hm).2
    have nb : b ∉ W := notMem_erase _ _
    have close (z : ℕ) (hz : z ∈ W) : ¬ R z a ∧ ¬ R z b := by
      have vz := sub hz
      exact ⟨fun ez => nb ((h.uniq a ha z vz b hb (h.sym _ vz _ ha ez) edge) ▸ hz),
        fun ez => na ((h.uniq b hb z vz a ha (h.sym _ vz _ hb ez) (h.sym _ ha _ hb edge)) ▸ hz)⟩
    have tw : ∀ z ∈ W, ∃ w ∈ W, R z w := by
      intro z hz
      obtain ⟨w,hw,ez⟩ := total z (sub hz)
      exact ⟨w,mem_erase.mpr ⟨fun e => (close _ hz).2 (e ▸ ez),
        mem_erase.mpr ⟨fun e => (close _ hz).1 (e ▸ ez),hw⟩⟩,ez⟩
    have lt : W ⊂ V := ⟨sub,fun le => na (le ha)⟩
    obtain ⟨A,B,eq,dis,ec,ra,rb,sa,sb⟩ :=
      ih W lt (h.smaller sub) tw (g.shortened ha hb ne sub na nb)
    have aw : A ⊆ W := eq ▸ subset_union_left
    have bw : B ⊆ W := eq ▸ subset_union_right
    have finish (C D : Points) (cw : C ⊆ W) (dw : D ⊆ W) (cd : C ∪ D = W)
        (dc : Disjoint C D) (cc : C.card = D.card) (rc : avoids R C) (rd : avoids R D)
        (sc : avoids S (insert a C)) (sd : avoids S (insert b D)) :
        insert a C ∪ insert b D = V ∧ Disjoint (insert a C) (insert b D) ∧
        (insert a C).card = (insert b D).card ∧ avoids R (insert a C) ∧
        avoids R (insert b D) ∧ avoids S (insert a C) ∧ avoids S (insert b D) := by
      refine ⟨?_,?_,?_,h.extend ha (cw.trans sub) rc ?_,h.extend hb (dw.trans sub) rd ?_,sc,sd⟩
      · have ew : insert a (insert b W) = V := by
          unfold W
          rw [insert_erase (mem_erase.mpr ⟨ne.symm,hb⟩),insert_erase ha]
        rw [← cd] at ew
        refine Eq.trans ?_ ew
        ext z
        simp only [mem_union,mem_insert]
        tauto
      · apply disjoint_left.mpr
        intro z zc zd
        rcases mem_insert.mp zc with rfl|mc <;> rcases mem_insert.mp zd with rfl|md
        · exact ne rfl
        · exact na (dw md)
        · exact nb (cw mc)
        · exact disjoint_left.mp dc mc md
      · rw [card_insert_of_notMem (fun hz => na (cw hz)),
          card_insert_of_notMem (fun hz => nb (dw hz)),cc]
      · rintro ⟨z,hz,ez⟩
        exact (close z (cw hz)).1 ez
      · rintro ⟨z,hz,ez⟩
        exact (close z (dw hz)).2 ez
    rcases g.orient ha hb (aw.trans sub) (bw.trans sub) dis sa sb with h1|h2
    · exact ⟨_,_,finish A B aw bw eq dis ec ra rb h1.1 h1.2⟩
    · exact ⟨_,_,finish B A bw aw ((union_comm _ _).trans eq) dis.symm ec.symm rb ra h2.1 h2.2⟩

end PairRule

end A401266Lean
