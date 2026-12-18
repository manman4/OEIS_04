import A403799Lean.Records
import Mathlib.Data.List.Lex
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max

/-! Canonical keys for families of parallel classes (canonicalize_t).
Order by the pair type and then by the sorted lists of triple masks.
Unlike an arbitrary collision-safe key, the minimum is a complete invariant. -/
namespace A403799
open Finset
open scoped Classical

def maskList (xs : List Point) : ℕ :=
  xs.foldr (fun i m => 2^i.val ||| m) 0

lemma mask_bit (v : Point) (xs : List Point) :
    (maskList xs).testBit v.val = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [maskList]
  | cons x xs ih =>
    change (2^x.val ||| maskList xs).testBit v.val = true ↔ _
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ih,decide_eq_true_eq,List.mem_cons]
    exact or_congr (Fin.val_inj.trans eq_comm) Iff.rfl

def faceMask (s : Face) := maskList (s.sort (· ≤ ·))

lemma faceMask_inj : Function.Injective faceMask := by
  intro s t eq
  ext v
  have m (a : Face) : (faceMask a).testBit v.val = true ↔ v ∈ a := by
    simp [faceMask,mask_bit]
  rw [← m s,← m t,eq]

def sortedCodes {α β : Type} [LinearOrder β] (f : α → β) (s : Finset α) :=
  (s.image f).sort (· ≤ ·)

lemma sortedCodes_inj {α β : Type} [LinearOrder β] {f : α → β} (h : Function.Injective f) :
    Function.Injective (sortedCodes f) := by
  intro s t eq
  apply image_injective h
  ext v
  simpa [sortedCodes] using (show v ∈ sortedCodes f s ↔ v ∈ sortedCodes f t by rw [eq])

abbrev ClassKey := Bool × Bundle
def classCode (k : ClassKey) : List (List ℕ) :=
  [k.1.toNat] :: sortedCodes (sortedCodes faceMask) k.2

lemma classCode_inj : Function.Injective classCode := by
  rintro ⟨i,H⟩ ⟨j,G⟩ h
  simp only [classCode,List.cons.injEq,and_true] at h
  exact Prod.ext (by cases i <;> cases j <;> simp_all)
    (sortedCodes_inj (sortedCodes_inj faceMask_inj) h.2)

def LeastClassKey (model : Bool → Grid) (H : Bundle) (k : ClassKey) :=
  Emitted model H k ∧ ∀ l, Emitted model H l → classCode k ≤ classCode l

lemma family_undo (p : Equiv.Perm Point) (H : Bundle) :
    relabelFamily p.symm (relabelFamily p H) = H := by
  simp [relabelFamily,image_image,Function.comp_def,relabel_undo]

lemma class_key_move {model H k} (p : Equiv.Perm Point) (h : Emitted model H k) :
    Emitted model (relabelFamily p H) k := by
  obtain ⟨A,q,sub,size,eq,rest⟩ := h
  have inj : Function.Injective (relabel p) :=
    Function.LeftInverse.injective (fun t => relabel_undo p t)
  have diff : relabelFamily p H \ relabelFamily p A = relabelFamily p (H \ A) :=
    (image_sdiff H A inj).symm
  refine ⟨relabelFamily p A,p.symm.trans q,image_mono _ sub,
    (card_image_of_injective A inj).trans size,?_,?_⟩
  · rw [family_trans,family_undo,eq]
  · rw [diff,family_trans,family_undo,rest]

theorem least_key_exists {model H} (test : MatrixCheck model) (h : PartialFamily H)
    (two : 2 ≤ H.card) : ∃ k, LeastClassKey model H k := by
  obtain ⟨B,sub,sz⟩ := exists_subset_card_eq two
  have ok : PartialFamily B :=
    ⟨fun i hi => h.1 _ (sub hi),fun _ a _ b ne => h.2 (sub a) (sub b) ne⟩
  obtain ⟨p,t,eq⟩ := normalize_pair test ok sz
  let S := (univ : Finset ClassKey).filter (Emitted model H)
  have mem (k) : k ∈ S ↔ Emitted model H k := by simp [S]
  have non : S.Nonempty := ⟨(t,relabelFamily p (H \ B)),(mem _).mpr ⟨B,p,sub,sz,eq,rfl⟩⟩
  obtain ⟨k,hk,le⟩ := exists_min_image S classCode non
  exact ⟨k,(mem _).mp hk,fun l hl => le l ((mem _).mpr hl)⟩

set_option maxHeartbeats 850000 in
/-- Before colouring, six parallel classes leave exactly two unused edges
at each point. If five triangles remain, they form a seventh parallel class. -/
theorem extraPool_seventh {F : Bundle} (h : PartialFamily F) (six : F.card = 6)
    (five : (extraPool F).card = 5) :
    PartialFamily (insert (extraPool F) F) ∧ (insert (extraPool F) F).card = 7 := by
  have prop (s : Face) (hs : s ∈ extraPool F) :
      s.card = 3 ∧ ∀ A ∈ F, ∀ t ∈ A, Compatible s t :=
    ⟨(mem_powersetCard.mp (mem_filter.mp hs).1).2,
      fun A ha t ht => (mem_filter.mp hs).2 t (mem_biUnion.mpr ⟨A,ha,ht⟩)⟩
  have avoid {s t : Face} {v : Point} (co : Compatible s t)
      (a : v ∈ s) (b : v ∈ t) : Disjoint (s.erase v) (t.erase v) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨ne,xs⟩ := mem_erase.mp hx
    have sub : ({x,v} : Face) ⊆ s ∩ t :=
      insert_subset (mem_inter.mpr ⟨xs,(mem_erase.mp hy).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨a,b⟩))
    have le := (card_le_card sub).trans co
    simp [ne] at le
  -- A residual triangle through v must consist of v and its two unused neighbours.
  have dis : Set.PairwiseDisjoint (↑(extraPool F) : Set Face) id := by
    intro s hs t ht ne
    apply disjoint_left.mpr
    intro v vs vt
    change v ∈ s at vs
    change v ∈ t at vt
    have ex (B : Blocks 15) (hb : B ∈ F) : ∃ u ∈ B, v ∈ u :=
      mem_biUnion.mp (show v ∈ B.biUnion id by rw [(h.1 B hb).2.1]; simp)
    let g : Blocks 15 → Face := fun B => if p : B ∈ F then (ex B p).choose else ∅
    have ok (B : Blocks 15) (hb : B ∈ F) : g B ∈ B ∧ v ∈ g B := by
      simpa [g,hb] using (ex B hb).choose_spec
    let f := fun B => (g B).erase v
    have sep : Set.PairwiseDisjoint (↑F : Set (Blocks 15)) f := by
      intro B hb C hc neq
      exact avoid (h.2 hb hc neq _ (ok B hb).1 _ (ok C hc).1) (ok B hb).2 (ok C hc).2
    have size (B) (hb : B ∈ F) : (f B).card = 2 := by
      simp [f, card_erase_of_mem (ok B hb).2, (h.1 B hb).2.2 _ (ok B hb).1]
    -- Each of the six classes accounts for two distinct neighbours of v.
    have twelve : (F.biUnion f).card = 12 := by
      rw [card_biUnion sep, sum_congr rfl size, sum_const, six]
      decide
    have eq (u : Face) (hu : u ∈ extraPool F) (vu : v ∈ u) :
        u = univ \ F.biUnion f := by
      have sub : u ⊆ univ \ F.biUnion f := by
        intro x hx
        refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
        intro m
        obtain ⟨B,hb,xb⟩ := mem_biUnion.mp m
        exact disjoint_left.mp (avoid ((prop u hu).2 B hb _ (ok B hb).1) vu (ok B hb).2)
          (mem_erase.mpr ⟨(mem_erase.mp xb).1,hx⟩) xb
      exact eq_of_subset_of_card_le sub (by simp [card_sdiff_of_subset (subset_univ _),twelve,(prop u hu).1])
    exact ne ((eq s hs vs).trans (eq t ht vt).symm)
  have cover : (extraPool F).biUnion id = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_biUnion dis]
    simp only [id_eq]
    rw [sum_congr rfl (fun s hs => (prop s hs).1),sum_const,five]
    simp
  have out : extraPool F ∉ F := by
    intro bad
    obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (extraPool F).card by omega)
    have co := (prop s hs).2 _ bad s hs
    simp [Compatible,(prop s hs).1] at co
  refine ⟨⟨?_,?_⟩,by rw [card_insert_of_notMem out,six]⟩
  · intro A ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨five,cover,fun s hs => (prop s hs).1⟩
    · exact h.1 _ ha
  · intro A ha B hb ne s hs t ht
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · exact False.elim (ne rfl)
    · exact (prop s hs).2 B hb t ht
    · simpa only [Compatible,inter_comm] using (prop t ht).2 A ha s hs
    · exact h.2 ha hb ne s hs t ht

/-- The seven-class branch can pass the entire residual pool to canonicalization. -/
theorem seventh_key_exists {model F} (test : MatrixCheck model) (h : PartialFamily F)
    (six : F.card = 6) (five : (extraPool F).card = 5) :
    ∃ k, LeastClassKey model (insert (extraPool F) F) k := by
  obtain ⟨valid, size⟩ := extraPool_seventh h six five
  exact least_key_exists test valid (by rw [size]; decide)

/-- A previously found smaller type makes the whole pair unnecessary. -/
lemma skip_larger_type (A B : Bundle) : classCode (false,A) < classCode (true,B) := by
  apply List.Lex.rel
  exact List.Lex.rel (by decide : false.toNat < true.toNat)

theorem class_key_iff_iso {model H G k l} (a : LeastClassKey model H k)
    (b : LeastClassKey model G l) :
    classCode k = classCode l ↔ ∃ p : Equiv.Perm Point, relabelFamily p H = G := by
  constructor
  · intro e
    have eq := classCode_inj e
    subst l
    obtain ⟨p,q,_,_,_,_,_,_,x,y⟩ := emitted_collision a.1 b.1
    exact ⟨_,family_collision x y rfl⟩
  · rintro ⟨p,rfl⟩
    have back := class_key_move p.symm b.1
    rw [family_undo] at back
    exact le_antisymm (a.2 _ back) (b.2 _ (class_key_move p a.1))

theorem class_reps_unique {model} (S : Finset Bundle) (key : Bundle → ClassKey)
    (best : ∀ H ∈ S, LeastClassKey model H (key H))
    (distinct : Set.InjOn (classCode ∘ key) ↑S) :
    ∀ H ∈ S, ∀ G ∈ S, ∀ p, relabelFamily p H = G → H = G := by
  intro H h G g p eq
  exact distinct h g ((class_key_iff_iso (best H h) (best G g)).mpr ⟨p,eq⟩)

end A403799
