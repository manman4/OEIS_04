import A403799Lean.OrderExists
import Mathlib.Data.List.Lex
import Mathlib.Data.Finset.Sort

/-! The STS key lists sorted triples in increasing order. The minimum
is taken over all orders admitted by the Pasch and closure conditions. -/
namespace A403799
open Finset
open scoped Classical

/-- Each point fits in one hexadecimal digit. -/
theorem triple_order (a b c x y z : Fin 15) :
    256*a.val + 16*b.val + c.val < 256*x.val + 16*y.val + z.val ↔
    a < x ∨ (a = x ∧ (b < y ∨ (b = y ∧ c < z))) := by omega

def blockList (s : Finset (Fin 15)) := s.sort (· ≤ ·)
def stsKey (P : Blocks 15) := (P.image blockList).sort (· ≤ ·)

lemma key_injective : Function.Injective stsKey := by
  have inj : Function.Injective blockList := by
    intro s t e
    ext x
    simpa [blockList] using (show x ∈ blockList s ↔ x ∈ blockList t by rw [e])
  intro P Q eq
  apply Finset.image_injective inj
  ext s
  simpa [stsKey] using (show s ∈ stsKey P ↔ s ∈ stsKey Q by rw [eq])

noncomputable def admissible (P : Blocks 15) := (copies P).filter stsOrder

def BestOrder (P Q : Blocks 15) :=
  Q ∈ admissible P ∧ ∀ U ∈ admissible P, stsKey Q ≤ stsKey U

theorem best_exists {P} (u : ThirdUnique P) : ∃ Q, BestOrder P Q := by
  obtain ⟨Q,h,ok⟩ := ordered_copy u
  exact exists_min_image (admissible P) stsKey ⟨Q,mem_filter.mpr ⟨h,ok⟩⟩

lemma copies_relabel (p : Lab) (P : Blocks 15) : copies (relabel p P) = copies P := by
  ext Q
  constructor
  · intro h
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨p.trans q,mem_univ _,relabel_trans ..⟩
  · intro h
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨p.symm.trans q,mem_univ _,by rw [relabel_trans,relabel_undo]⟩

theorem same_minimum {P Q U V} (x : BestOrder P U) (y : BestOrder Q V)
    (p : Lab) (e : relabel p P = Q) : U = V := by
  have eq : admissible Q = admissible P := by rw [← e,admissible,copies_relabel,admissible]
  unfold BestOrder at y
  rw [eq] at y
  exact key_injective (le_antisymm (x.2 V y.1) (y.2 U x.1))

theorem key_iff_iso {P Q U V} (x : BestOrder P U) (y : BestOrder Q V) :
    stsKey U = stsKey V ↔ ∃ p : Lab, relabel p P = Q := by
  constructor
  · intro e
    obtain ⟨p,_,a⟩ := mem_image.mp (mem_filter.mp x.1).1
    obtain ⟨q,_,b⟩ := mem_image.mp (mem_filter.mp y.1).1
    exact ⟨_,(sts_collision (a.trans ((key_injective e).trans b.symm))).1⟩
  · rintro ⟨p,e⟩
    exact congrArg stsKey (same_minimum x y p e)

noncomputable def bestCount (P Q : Blocks 15) :=
  ((univ : Finset Lab).filter fun p =>
    (firstScores (fun i => paschScore P (p.symm i)) ∧ closureOrder (relabel p P)) ∧
    stsKey (relabel p P) = stsKey Q).card

theorem best_count {P Q} (h : BestOrder P Q) : bestCount P Q = (labellings P P).card := by
  obtain ⟨found,ok⟩ := mem_filter.mp h.1
  unfold bestCount
  simp only [key_injective.eq_iff]
  exact sts_order_count P Q found ok

/-- The set of stored keys is duplicate-free. Isomorphic inputs have
the same minimum, so there is no independent orbit-disjointness premise. -/
theorem canonical_mass (S : Finset (Blocks 15)) (best : Blocks 15 → Blocks 15)
    (ok : ∀ P ∈ S, BestOrder P (best P))
    (distinct : Set.InjOn (fun P => stsKey (best P)) ↑S) :
    (S.biUnion copies).card = ∑ P ∈ S, Nat.factorial 15 / bestCount P (best P) := by
  have unique : ∀ P ∈ S, ∀ Q ∈ S, ∀ p : Lab, relabel p P = Q → P = Q := by
    intro P hp Q hq p eq
    exact distinct hp hq ((key_iff_iso (ok P hp) (ok Q hq)).mpr ⟨p,eq⟩)
  rw [labelled_mass S unique]
  exact sum_congr rfl (fun P hp => by rw [best_count (ok P hp)])

end A403799
