import A401266Lean.IncidentLabels

/-! The tests on one or two outside points involve only the inner system,
the rows and the labels. The numbered outside points can be permuted. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace Rows15
abbrev Labels := ℕ → ℕ → ℕ → Prop

structure Checks (R : Points) (B : Family) (S : Points) (edge : RelationOnPoints)
    (r : ℕ → Family) (l : Labels) : Prop where
  single : ∀ x ∈ S, RowSearch.Feasible (unused B R) (targets R B 8) (r x)
  edges : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (edge x y ↔ ∃ z ∈ R, l x y z)
  holes : ∀ x ∈ S, ∀ z ∈ R, z ∉ (r x).biUnion id ↔ ∃ y ∈ S, x ≠ y ∧ l x y z
  sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (r x) (r y)
  double : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ I ∈ targets R B 7,
    Free (r x) I → Free (r y) I → ∃ z ∈ I, l x y z

theorem Checks.reindex {R S : Points} {B : Family} {E F : RelationOnPoints}
    {r : ℕ → Family} {l : Labels} (c : Checks R B S E r l)
    (g : ℕ → ℕ) (hg : T.image g = S) (hi : Set.InjOn g T)
    (he : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (F x y ↔ E (g x) (g y))) :
    Checks R B T F (r ∘ g) (fun x y => l (g x) (g y)) := by
  have sub (x : ℕ) (hx : x ∈ T) : g x ∈ S := hg ▸ mem_image_of_mem g hx
  have ne {x y : ℕ} (hx : x ∈ T) (hy : y ∈ T) (hn : x ≠ y) :
      g x ≠ g y := fun eq => hn (hi hx hy eq)
  refine ⟨fun x hx => c.single _ (sub x hx),?_,?_,
    fun x hx y hy hn => c.sep _ (sub x hx) _ (sub y hy) (ne hx hy hn),
    fun x hx y hy hn => c.double _ (sub x hx) _ (sub y hy) (ne hx hy hn)⟩
  · exact fun x hx y hy hn => (he x hx y hy hn).trans
      (c.edges _ (sub x hx) _ (sub y hy) (ne hx hy hn))
  · intro x hx z hz
    rw [Function.comp_apply,c.holes _ (sub x hx) _ hz]
    constructor
    · rintro ⟨u,hu,hne,hl⟩
      rw [← hg] at hu
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
      exact ⟨y,hy,fun e => hne (congrArg g e),hl⟩
    · rintro ⟨y,hy,hn,hl⟩
      exact ⟨g y,sub y hy,ne hx hy hn,hl⟩

def matchEdges (f : ℕ → ℕ) : RelationOnPoints := fun a b => f a = b

def armEdges (D : Points) (f : ℕ → ℕ) (a b : ℕ) : RelationOnPoints :=
  fun x y => (x ∈ D ∧ y ∈ D) ∨ (x ∈ D ∧ f x = y) ∨
    (y ∈ D ∧ f y = x) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem match_symmetry {g f : ℕ → ℕ} (hg : Function.Injective g)
    (comm : ∀ x ∈ T, f (g x) = g (f x)) (hx : x ∈ T) (y : ℕ) :
    matchEdges f x y ↔ matchEdges f (g x) (g y) := by
  unfold matchEdges
  rw [comm x hx,hg.eq_iff]

theorem arm_symmetry {g f : ℕ → ℕ} {D : Points} {a b : ℕ} (hg : Function.Injective g)
    (keep : ∀ x, g x ∈ D ↔ x ∈ D) (comm : ∀ x ∈ D, f (g x) = g (f x))
    (tail : (g a = a ∧ g b = b) ∨ (g a = b ∧ g b = a)) (x y : ℕ) :
    armEdges D f a b x y ↔ armEdges D f a b (g x) (g y) := by
  have arm (u v : ℕ) : (g u ∈ D ∧ f (g u) = g v) ↔ (u ∈ D ∧ f u = v) := by
    rw [keep]
    exact and_congr_right fun hu => by rw [comm _ hu,hg.eq_iff]
  unfold armEdges
  rw [arm x y,arm y x,keep x,keep y]
  rcases tail with ⟨ea,eb⟩ | ⟨ea,eb⟩
  · have ha (v : ℕ) : g v = a ↔ v = a := by
      conv_lhs => rhs; rw [← ea]
      exact hg.eq_iff
    have hb (v : ℕ) : g v = b ↔ v = b := by
      conv_lhs => rhs; rw [← eb]
      exact hg.eq_iff
    simp only [ha,hb]
  · have ha (v : ℕ) : g v = a ↔ v = b := by rw [← eb,hg.eq_iff]
    have hb (v : ℕ) : g v = b ↔ v = a := by rw [← ea,hg.eq_iff]
    simp only [ha,hb]
    grind

end Rows15

end A401266Lean
