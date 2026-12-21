import A401266Lean.PickExchange
import A401266Lean.Small

/-! Choose two points of the isolated block first. Their partners in the new link exclude at most two of the remaining seven points. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {S C P D F : Points} {M : Family}

theorem PairsOn.forbidden (g : PairsOn S M) (ds : D ⊆ S) :
    ∃ B : Points, B.card ≤ D.card ∧ ∀ a ∈ D, ∀ b ∈ S, paired M a b → b ∈ B := by
  classical
  have ex (a : ℕ) : ∃ z : ℕ, a ∈ D → ∀ b ∈ S, paired M a b → b = z := by
    by_cases ha : a ∈ D
    · by_cases h : ∃ b ∈ S, paired M a b
      · obtain ⟨z,hz,ez⟩ := h
        exact ⟨z,fun _ b hb eb => g.rule.uniq a (ds ha) b hb z hz eb ez⟩
      exact ⟨0,fun _ b hb eb => (h ⟨b,hb,eb⟩).elim⟩
    exact ⟨0,fun h => (ha h).elim⟩
  let f := fun a => Classical.choose (ex a)
  refine ⟨D.image f,card_image_le,?_⟩
  intro a ha b hb ep
  exact mem_image.mpr ⟨a,ha,(Classical.choose_spec (ex a) ha b hb ep).symm⟩

namespace System
variable (h : System V H)
include h

theorem add_isolated_part (hi : Isolated (restrict H S) C)
    (dc : D ⊆ C) (cd : D.card = 2) (fp : F ⊆ S \ C) (ff : Free H F) :
    Free H (D ∪ F) := by
  intro t ht sub
  have cs := (mem_restrict.mp hi.1).2
  have ts : t ∈ restrict H S := mem_restrict.mpr
    ⟨ht,sub.trans (union_subset (dc.trans cs) (fp.trans sdiff_subset))⟩
  by_cases ne : t = C
  · subst t
    have le : C ⊆ D := fun _ hz => (mem_union.mp (sub hz)).resolve_right
      (fun hm => (mem_sdiff.mp (fp hm)).2 hz)
    have := card_le_card le
    rw [h.triple _ ht,cd] at this
    omega
  exact ff _ ht (fun _ hz => (mem_union.mp (sub hz)).resolve_left
    (fun hm => disjoint_left.mp (hi.2 _ ts ne) (dc hm) hz))

theorem avoid_new_link (hi : Isolated (restrict H S) C)
    (ny : y ∉ S) (clean : row H (S \ C) y = ∅)
    (dc : D ⊆ C) (fp : F ⊆ S \ C)
    (safe : ∀ a ∈ D, ∀ b ∈ F, ¬ paired (row H S y) a b) :
    Free (row H S y) (D ∪ F) := by
  intro p hp sub
  have nd := (h.row_unused ny hp).2 _ hi.1
  obtain ⟨b,bp,nb⟩ := not_subset.mp nd
  have bf := (mem_union.mp (sub bp)).resolve_left (fun hm => nb (dc hm))
  have nf : ¬ p ⊆ F := by
    intro hs
    have hm : p ∈ row H (S \ C) y := mem_row.mpr ⟨hs.trans fp,(mem_row.mp hp).2⟩
    rw [clean] at hm
    exact notMem_empty _ hm
  obtain ⟨a,ap,na⟩ := not_subset.mp nf
  have ad := (mem_union.mp (sub ap)).resolve_right na
  have ab : a ≠ b := fun e => na (e.symm ▸ bf)
  have eq : ({a,b} : Points) = p := eq_of_subset_of_card_le
    (insert_subset ap (singleton_subset_iff.mpr bp))
    (by rw [(mem_row.mp hp).2.1,card_eq_two.mpr ⟨_,_,ab,rfl⟩])
  exact safe _ ad _ bf ⟨ab,by rw [eq]; exact hp⟩

theorem seven_after_swap (hi : Isolated (restrict H S) C)
    (pc : (S \ C).card = 8) (hx : x ∈ S \ C) (ny : y ∉ S)
    (clean : row H (S \ C) y = ∅) :
    7 ≤ alpha (insert y (S.erase x)) (restrict H (insert y (S.erase x))) := by
  have cs := (mem_restrict.mp hi.1).2
  have cc := h.triple _ (mem_restrict.mp hi.1).1
  obtain ⟨D,dc,cd⟩ := exists_subset_card_eq (s:=C) (n:=2) (by omega)
  obtain ⟨B,cb,hb⟩ := (h.row_pairs ny).forbidden (dc.trans cs)
  let W := (S \ C).erase x \ B
  have cw : 5 ≤ W.card := by
    have le := le_card_sdiff B ((S \ C).erase x)
    rw [card_erase_of_mem hx,pc] at le
    unfold W
    omega
  obtain ⟨F,fw,ff,cf⟩ := alpha_attained (h.restrictTo W)
  have four := (four_le_f_five.trans (f_mono cw)).trans (f_le_alpha (h.restrictTo W))
  have fp : F ⊆ S \ C := fun _ hz => (mem_erase.mp (mem_sdiff.mp (fw hz)).1).2
  have fs : F ⊆ S := fp.trans sdiff_subset
  have ds := dc.trans cs
  have safe : ∀ a ∈ D, ∀ b ∈ F, ¬ paired (row H S y) a b :=
    fun a ha b hz e => (mem_sdiff.mp (fw hz)).2 (hb a ha b (fs hz) e)
  have free := (h.free_insert (union_subset ds fs) (x:=y)).mpr
    ⟨h.add_isolated_part hi dc cd fp ((free_restrict fw).mp ff),
      h.avoid_new_link hi ny clean dc fp safe⟩
  have sub : insert y (D ∪ F) ⊆ insert y (S.erase x) := by
    apply insert_subset_insert
    exact union_subset (fun _ hm => mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp hx).2 (e ▸ dc hm),ds hm⟩)
      (fun _ hm => mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp (fw hm)).1).1,fs hm⟩)
  have le := le_alpha sub ((free_restrict sub).mpr free)
  have dis : Disjoint D F := disjoint_left.mpr fun _ hd hf =>
    (mem_sdiff.mp (fp hf)).2 (dc hd)
  rw [card_insert_of_notMem (fun hz => ny (union_subset ds fs hz)),
    card_union_of_disjoint dis,cd] at le
  omega

end System

end A401266Lean
