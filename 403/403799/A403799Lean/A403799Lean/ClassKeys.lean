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
