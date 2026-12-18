import A403799Lean.Canonical
import A403799Lean.RootTransfer

/-! The completed rooted systems used in the 14-vertex check satisfy
the pair uniqueness needed for canonicalization. -/
namespace A403799
open Finset
open scoped Classical

/-- Blocks through the new point are encoded by their two old
points. The last two clauses cover root pairs and old pairs. -/
def Completed (T : Blocks 14) (M : PairSet 14) :=
  (∀ s ∈ T, s.card = 3) ∧ (∀ e ∈ M, e.card = 2) ∧
  (∀ v : Fin 14, ∃! e, e ∈ M ∧ v ∈ e) ∧
  ∀ e ∈ edges (univ : Finset (Fin 14)), ∃! s, s ∈ T ∪ M ∧ e ⊆ s

lemma same_block {T M} (h : Completed T M) {s t : Finset (Fin 15)}
    (hs : s ∈ adjoinRoot T M) (ht : t ∈ adjoinRoot T M) {x y : Fin 15} (ne : x ≠ y)
    (xs : x ∈ s) (ys : y ∈ s) (xt : x ∈ t) (yt : y ∈ t) : s = t := by
  have root (i : Fin 14) (S : Finset (Fin 15)) (mem : S ∈ adjoinRoot T M)
      (hz : (0 : Fin 15) ∈ S) (hi : i.succ ∈ S) :
      ∃ u, u ∈ M ∧ i ∈ u ∧ S = insert 0 (u.image Fin.succ) := by
    rcases mem_union.mp mem with a|b
    · obtain ⟨u,_,rfl⟩ := mem_image.mp a
      simp at hz
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp b
      exact ⟨u,hu,by simpa using hi,rfl⟩
  have rt (i : Fin 14) (sz : 0 ∈ s) (si : i.succ ∈ s) (tz : 0 ∈ t) (ti : i.succ ∈ t) :
      s = t := by
    obtain ⟨u,hu,iu,es⟩ := root i s hs sz si
    obtain ⟨v,hv,iv,et⟩ := root i t ht tz ti
    rw [es,et,(h.2.2.1 i).unique ⟨hu,iu⟩ ⟨hv,iv⟩]
  by_cases a : x = 0
  · subst x
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm ne)
    exact rt i xs ys xt yt
  by_cases b : y = 0
  · subst y
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero a
    exact rt i ys xs yt xt
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero a
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero b
  have ij : i ≠ j := fun e => ne (congrArg Fin.succ e)
  have un := h.2.2.2 {i,j} (mem_powersetCard.mpr ⟨subset_univ _,by simp [ij]⟩)
  let lift (u : Finset (Fin 14)) :=
    if u.card = 2 then insert (0 : Fin 15) (u.image Fin.succ) else u.image Fin.succ
  have old (A : Finset (Fin 15)) (am : A ∈ adjoinRoot T M) (ai : i.succ ∈ A)
      (aj : j.succ ∈ A) : ∃ u, (u ∈ T ∪ M ∧ ({i,j} : Finset (Fin 14)) ⊆ u) ∧ A = lift u := by
    rcases mem_union.mp am with r|w
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp r
      simp at ai aj
      exact ⟨u,⟨mem_union_left _ hu, by intro x hx; simp at hx; rcases hx with rfl|rfl <;> assumption⟩,by simp [lift,h.1 u hu]⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp w
      simp at ai aj
      exact ⟨u,⟨mem_union_right _ hu, by intro x hx; simp at hx; rcases hx with rfl|rfl <;> assumption⟩,by simp [lift,h.2.1 u hu]⟩
  obtain ⟨u,hu,es⟩ := old s hs xs ys
  obtain ⟨v,hv,et⟩ := old t ht xt yt
  rw [es,et,un.unique hu hv]

theorem third_completion {T M} (h : Completed T M) : ThirdUnique (adjoinRoot T M) := by
  intro a b c d ab ac bc ad bd s t
  have eq := same_block h s t ab (by simp) (by simp) (by simp) (by simp)
  have mem : c ∈ ({a,b,d} : Finset (Fin 15)) := by rw [← eq]; simp
  simpa [Ne.symm ac,Ne.symm bc] using mem

/-- The representatives may be stored in any labelling. A minimum
exists for each. Distinct minimum keys suffice for the labelled sum. -/
theorem stored_mass (S : Finset (Blocks 15))
    (source : ∀ P ∈ S, ∃ T M p, Completed T M ∧ relabel p (adjoinRoot T M) = P) :
    ∃ best : Blocks 15 → Blocks 15, (∀ P ∈ S, BestOrder P (best P)) ∧
      (Set.InjOn (fun P => stsKey (best P)) ↑S →
       (S.biUnion copies).card = ∑ P ∈ S, Nat.factorial 15 / bestCount P (best P)) := by
  have ex (P : Blocks 15) : ∃ Q, P ∈ S → BestOrder P Q := by
    by_cases h : P ∈ S
    · obtain ⟨T,M,p,ok,rfl⟩ := source P h
      obtain ⟨Q,b⟩ := best_exists (third_relabel p (third_completion ok))
      exact ⟨Q,fun _ => b⟩
    exact ⟨P,fun bad => (h bad).elim⟩
  choose best hb using ex
  exact ⟨best,hb,canonical_mass S best hb⟩

end A403799
