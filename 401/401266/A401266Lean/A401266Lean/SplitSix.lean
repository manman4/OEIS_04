import A401266Lean.SplitFive
import A401266Lean.TenOptions
import A401266Lean.TenModes
import A401266Lean.TenRebuild

/-! For the ten-block side, the identification of the representative and the exclusion of the three modes are separate finite inputs. Only the core and at most three outside vertices at a time enter the cover conditions. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace FinalSplit
open SevenRoutes RowSearch
variable {X Y D P Q R : Points} {E G : Family} {a b c d z k : ℕ} {e : ℕ → ℕ}


open TenModel

def TenClass : Prop :=
  ∀ X G, Side X G → X.card = 11 → G.card = 10 → Iso side blocks X G

def Mode (H : Family) (Y D : Points) (a b c : ℕ) (e : ℕ → ℕ) :=
  (c = e 1) ∨ ((c ∉ D ∨ c = e 0) ∧
    ∃ l ∈ Y, ∃ r ∈ Y, l < r ∧
      ({a,l} : Points) ∈ row H (base a b Y) (e 1) ∧
      ({a,r} : Points) ∈ row H (base a b Y) (e 2))

def SixRows (V : Points) (H : Family) (X Y D : Points) (a b c : ℕ) :=
  let T := coreSet a b Y D
  let G := restrict H T
  let W := X \ D
  T.card = 15 ∧ G.card = 17 ∧
  (∀ y ∈ Y, 3 ≤ degree G y ∧ degree G y ≤ 6 ∧ (row H W y).card = degree G y - 3) ∧
  (∑ y ∈ Y, (degree G y - 3)) = (if c ∈ D then 5 else 4) ∧
  (∀ i ∈ W, let S := T.filter (fun z => z ∈ neighbors H V i ∧ ¬ ∃ p ∈ row H W z, i ∈ p)
            LabelStep.option T Y G S (row H T i)) ∧
  PrefixChecks.Good H T W (row H T) (row H W)

def TestSix : Prop :=
  ∀ V H a b c d X Y D e, System V H → V.card = 23 → H.card = 83 →
    Sides V H a b c d X Y → Side X (restrict H X) → (restrict H X).card = 10 →
    Side Y (restrict H Y) → (restrict H Y).card = 8 →
    Names H X D e → d ∈ X \ D → Mode H Y D a b c e →
    CoreCover H (base a b Y) D → ¬ SixRows V H X Y D a b c

theorem six (cls : TenClass) (check : TestSix) (s : SplitBounds V H a b c d X Y)
    (h : System V H) (hv : V.card = 23) (hc : H.card = 83) (ha : alpha V H ≤ 8)
    (floor14 : Min14 V H) (cx : (restrict H X).card = 10) (cy : (restrict H Y).card = 8) :
    False := by
  obtain ⟨sx,sy⟩ := both s h
  obtain ⟨D,e,n⟩ := choose_names (cls X _ sx s.cx cx)
  obtain ⟨i,j,k,l,u,_,_,out⟩ := s.toSides.orient_ends n.block
  obtain ⟨f,nf,mode⟩ := n.normalize u h hv hc out
  have o : Oriented V H i j k l X Y := Or.inl u
  obtain ⟨ct,cg,stats⟩ := u.fifteen_stats h hv hc nf.block nf.sum_five cy floor14
  refine check _ _ _ _ _ _ _ _ _ _ h hv hc u sx cx sy cy nf out mode
    (u.core_tests h nf.block s.alphaY ha).1
    ⟨ct,cg,stats,nf.excess u h hv hc out cy floor14,?_,?_⟩
  · intro r hr
    let pick := fun W : Points => if p : W.Nonempty then W.min' p else 0
    have choice (W : Points) (p : W.Nonempty) : pick W ∈ W := by
      simp only [pick,dif_pos p]
      exact min'_mem W p
    exact (nf.actual_option u h ha hr choice).1
  · apply PrefixChecks.necessary h ha (o.core_sub (mem_restrict.mp nf.block).2)
    · rw [o.outside]
    · exact fun _ _ => rfl
    · intro z hz p hp
      rw [o.outside]

end FinalSplit

end A401266Lean
