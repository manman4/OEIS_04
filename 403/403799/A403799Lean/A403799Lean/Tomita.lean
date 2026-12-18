import A403799Lean.SearchPacking

/-! A prefix in the Tomita order consists of whole greedy rounds and
possibly part of the last round. Reverse traversal removes one candidate
on either branch. Only the include branch increases the packing size. -/
namespace A403799
open Finset
namespace Tomita
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

/-- A round may stop after any number of picks. Every later pick must
come from the candidates left by the compatibility filter. -/
inductive Round : Finset V → Finset V → Prop
  | stop (S) : Round S ∅
  | take {S A v} (hv : v ∈ S)
      (tail : Round ((S.erase v).filter (fun w => ¬ R v w)) A) : Round S (insert v A)

theorem round_sound (sym : Symmetric R) {S A} (h : Round R S A) :
    A ⊆ S ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ R x y := by
  induction h with
  | stop => simp
  | @take S A v hv _ ih =>
    refine ⟨insert_subset hv (ih.1.trans ((filter_subset _ _).trans (erase_subset _ _))),?_⟩
    intro x hx y hy ne
    rcases mem_insert.mp hx with h1|h1 <;> rcases mem_insert.mp hy with h2|h2
    · exact (ne (h1.trans h2.symm)).elim
    · subst x; exact (mem_filter.mp (ih.1 h2)).2
    · subst y; exact fun e => (mem_filter.mp (ih.1 h1)).2 (sym e)
    · exact ih.2 x h1 y h2 ne

/-- The current prefix contains the preceding rounds and the retained
part of the last one. -/
inductive Prefix : Finset V → ℕ → Prop
  | nil : Prefix ∅ 0
  | add {S A U r} (prev : Prefix S r) (step : Round R U A) (fresh : Disjoint S A) :
      Prefix (S ∪ A) (r+1)

theorem prefix_colours (sym : Symmetric R) {S r} (h : Prefix R S r) :
    ∃ c : V → ℕ, (∀ x ∈ S, c x < r) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y → c x ≠ c y := by
  induction h with
  | nil => exact ⟨fun _ => 0,by simp⟩
  | @add S A U r _ step fresh ih =>
    obtain ⟨c,lt,ok⟩ := ih
    have sep := (round_sound R sym step).2
    refine ⟨fun x => if x ∈ S then c x else r,fun x _ => ?_,?_⟩
    · simp only
      split
      · exact Nat.lt_succ_of_lt (lt x ‹_›)
      · omega
    intro x hx y hy ne adj
    simp only
    by_cases a : x ∈ S <;> by_cases b : y ∈ S <;> simp only [if_pos,if_neg,a,b]
    · exact ok x a y b ne adj
    · exact (lt x a).ne
    · exact (lt y b).ne'
    · exact (sep x ((mem_union.mp hx).resolve_left a) y ((mem_union.mp hy).resolve_left b) ne adj).elim

theorem prefix_bound (sym : Symmetric R) (irr : Irreflexive R)
    {S P : Finset V} {r} (h : Prefix R S r) (sub : P ⊆ S) (good : Set.Pairwise ↑P R) :
    P.card ≤ r := by
  obtain ⟨c,lt,ok⟩ := prefix_colours R sym h
  by_cases pos : 0 < r
  · let col : V → Fin r := fun x => if a : x ∈ S then ⟨c x,lt x a⟩ else ⟨0,pos⟩
    apply tomita_bound R sub good col
    intro x hx y hy e eq
    have ne : x ≠ y := by rintro rfl; exact irr x e
    exact ok x hx y hy ne e (by simpa [col,hx,hy] using congrArg Fin.val eq)
  · have z : P = ∅ := eq_empty_of_forall_notMem (fun x hx => pos (Nat.zero_lt_of_lt (lt x (sub hx))))
    simp [z]

/-- The target is the set of selections still to be made. A prefix can
be recoloured at any recursive call. The same certificate also allows
keeping the old colours when a suffix is removed. -/
inductive Visited (lo hi : ℕ) : ℕ → Finset V → Finset V → Prop
  | emit {n S} (a : lo ≤ n) (b : n ≤ hi) : Visited lo hi n S ∅
  | more {n S P} (room : n < hi) (count : lo ≤ n + S.card)
      (bound : ∀ r, Prefix R S r → lo ≤ n + r)
      (skip : ∀ v ∈ S, v ∉ P → Visited lo hi n (S.erase v) P)
      (take : ∀ v ∈ S, v ∈ P → Visited lo hi (n+1) ((S.erase v).filter (R v)) (P.erase v)) :
      Visited lo hi n S P

theorem visits (sym : Symmetric R) (irr : Irreflexive R)
    {lo hi n : ℕ} {S P : Finset V} (sub : P ⊆ S) (good : Set.Pairwise ↑P R)
    (a : lo ≤ n + P.card) (b : n + P.card ≤ hi) : Visited R lo hi n S P := by
  induction S using Finset.strongInductionOn generalizing n P with
  | _ S ih =>
    by_cases e : P = ∅
    · subst P; simp only [card_empty,add_zero] at a b; exact .emit a b
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    have le := card_le_card sub
    refine .more (by omega) (by omega) (fun r h => ?_) ?_ ?_
    · have := prefix_bound R sym irr h sub good
      omega
    · intro v hv miss
      exact ih _ (erase_ssubset hv) ((split_packing R sub good v).resolve_right (fun q => miss q.1)) good a b
    · intro v hv hit
      have inc := ((split_packing R sub good v).resolve_left (fun e => (mem_erase.mp (e hit)).1 rfl)).2
      have smaller := Finset.ssubset_of_subset_of_ssubset (filter_subset (R v) (S.erase v)) (erase_ssubset hv)
      refine ih _ smaller inc ?_ ?_ ?_
      · exact fun _ hx _ hy ne => good (mem_erase.mp hx).2 (mem_erase.mp hy).2 ne
      · rw [card_erase_of_mem hit]; omega
      · rw [card_erase_of_mem hit]; omega

end Tomita

open scoped Classical

noncomputable def extraPool (F : Bundle) := ((univ : Face).powersetCard 3).filter fun s =>
  ∀ t ∈ F.biUnion id, Compatible s t

def joinable (s t : Face) : Prop := s ≠ t ∧ Compatible s t
instance : DecidableRel joinable := fun s t => by unfold joinable Compatible; infer_instance

def Reached (F : Bundle) (X : Blocks 15) : Prop :=
  Tomita.Visited joinable (30-5*F.card) (35-5*F.card) 0 (extraPool F) X

theorem packing_visited {F X} (h : Packing F X) : Reached F X := by
  have a := h.range
  have b := h.count
  unfold Reached
  apply Tomita.visits joinable
  · intro x y e
    exact ⟨e.1.symm,by simpa [Compatible,inter_comm] using e.2⟩
  · exact fun _ e => e.1 rfl
  · intro s hs
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(h.extras s hs).1⟩,(h.extras s hs).2⟩
  · exact fun _ hx _ hy ne => ⟨ne,h.pairs hx hy ne⟩
  · omega
  · omega

end A403799
