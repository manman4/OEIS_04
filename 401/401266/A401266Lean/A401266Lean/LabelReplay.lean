import A401266Lean.LabelStep

/-! Any ordering of the required pairs admits the true assignment. Discarding an unused opposite pair amounts to removing it from the initial domain. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace LabelStep

inductive Replay (H : Family) (W Y : Points) (pick : Family → Points) : Family → Prop
  | done : Replay H W Y pick ∅
  | assign {F : Family} {z : ℕ} (p : pick F ∈ F) (zy : z ∈ Y)
      (actual : pick F ∈ row H W z) (room : 0 < left H W F z)
      (available : Disjoint (pick F) (busy H W F z))
      (next : Replay H W Y pick (F.erase (pick F))) : Replay H W Y pick F

theorem replay {F : Family} (h : System V H) (sep : Disjoint W Y)
    {pick : Family → Points} (choose : ∀ f : Family, f.Nonempty → pick f ∈ f)
    (required : ∀ p ∈ F, ∃ z ∈ Y, p ∈ row H W z) : Replay H W Y pick F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases em : F = ∅
    · subst F; exact .done
    have m := choose F (nonempty_iff_ne_empty.mpr em)
    obtain ⟨z,hz,actual⟩ := required _ m
    have ok := step h (fun e => disjoint_left.mp sep e hz) m actual
    exact .assign m hz actual ok.1 ok.2.1
      (ih _ (erase_ssubset m) fun _ e => required _ (mem_erase.mp e).2)

theorem all_labels (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23)
    {pick : Family → Points} (choose : ∀ f : Family, f.Nonempty → pick f ∈ f) (sw : W ⊆ X) :
    let F := (unused (restrict H X) W).erase {c,d}
    Replay H W Y pick F ∧
      ∀ z ∈ Y, left H W F z = (row H W z).card ∧ busy H W F z = ∅ := by
  refine ⟨replay h (s.dis.mono_left sw) choose ?_,?_⟩
  · intro p hp
    obtain ⟨ne,m⟩ := mem_erase.mp hp
    exact ((s.side_label h hv sw m).mp ne).exists
  · intro z hz
    apply initial
    intro p hp
    obtain ⟨sub,sz,t⟩ := mem_row.mp hp
    have mx : p ∈ row H X z := mem_row.mpr ⟨sub.trans sw,sz,t⟩
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,sz⟩,
      (h.row_unused (fun e => disjoint_left.mp s.dis e hz) mx).2⟩⟩
    rintro rfl
    exact (mem_filter.mp s.opposite).2 _ t (subset_insert _ _)

def option (T Y : Points) (G : Family) (S : Points) (M : Family) : Prop :=
  PairsOn S M ∧ M.biUnion id = S ∧
    RowSearch.Feasible ((unused G T).filter fun p => (p ∩ Y).Nonempty) (targets T G 8) M

theorem cache {S : Points} {M G : Family} {pick : Points → ℕ}
    (choose : ∀ S : Points, S.Nonempty → pick S ∈ S) (eq : S = U) (ok : option T Y G S M) :
    option T Y G U M ∧ SideLayers.Trace pick true
      ((unused G T).filter fun p => (p ∩ Y).Nonempty) U M.card M := by
  subst U
  exact ⟨ok,SideLayers.reconstruct choose ok.1 ok.2.2.1 le_rfl (fun _ => ok.2.1)⟩

end LabelStep

end A401266Lean
