import A401266Lean.LabelReplay

/-! A free core pair avoiding the ten-point side cannot be completed outside the core. It must be a global gap, either the root pair or the second root with the first opposite endpoint. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace Sides
variable (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
include s
include h hv hc

theorem excluded (hd : D ∈ restrict H X) (out : d ∈ X \ D) :
    let T := coreSet a b Y D
    (unused (restrict H T) T).filter (fun p => ¬ (p ∩ Y).Nonempty) =
      if c ∈ D then ({{a,b},{b,c}} : Family) else {{a,b}} := by
  let T := coreSet a b Y D
  have o : Oriented V H a b c d X Y := Or.inl s
  have sub : T ⊆ V := o.core_sub (mem_restrict.mp hd).2
  have nd : d ∉ T := (mem_sdiff.mp (show d ∈ V \ T by unfold T; rw [o.outside]; exact out)).2
  have no : a ∉ Y := fun e => o.flip.root_away e (by simp)
  have nb : b ∉ Y := fun e => o.flip.root_away e (by simp)
  have nc : c ∉ Y := disjoint_left.mp s.dis (s.ends (by simp))
  have tr : ({a,b} : Points) ⊆ T :=
    insert_subset (by simp [T,coreSet,base]) (singleton_subset_iff.mpr (by simp [T,coreSet,base]))
  have live (p : Points) (sp : p ⊆ T) (gap : p ∈ unused H V) (ny : ¬ (p ∩ Y).Nonempty) :
      p ∈ (unused (restrict H T) T).filter (fun q => ¬ (q ∩ Y).Nonempty) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sp,(mem_powersetCard.mp
      (mem_filter.mp gap).1).2⟩,fun _ m => (mem_filter.mp gap).2 _ (mem_restrict.mp m).1⟩,ny⟩
  have ab := live _ tr s.edge (by simp only [Finset.Nonempty,mem_inter,mem_insert,mem_singleton]; grind)
  ext p
  constructor
  · intro hm
    obtain ⟨free,ny⟩ := mem_filter.mp hm
    obtain ⟨pwr,_⟩ := mem_filter.mp free
    obtain ⟨sp,sz⟩ := mem_powersetCard.mp pwr
    have gap : p ∈ unused H T := by
      by_contra done
      obtain ⟨z,hz,lab⟩ := h.outside_label free done
      change z ∈ V \ T at hz
      rw [show V \ T = X \ D from o.outside] at hz
      exact ny (s.meets_right h hd hz lab)
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp sz
    have xt := sp (mem_insert_self _ _)
    have yt := sp (show y ∈ ({x,y} : Points) by simp)
    have uv : ({x,y} : Points) ∈ unused H V :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sp.trans sub,sz⟩,(mem_filter.mp gap).2⟩
    have my : y ∈ missingPartners V H x := (h.unused_iff (sub xt)).mpr uv
    have mx := (h.missing_symm (sub xt) (sub yt)).mp my
    have low (w : ℕ) (wt : w ∈ T) (defi : w ∈ deficient23 V H) :
        w = a ∨ w = b ∨ (w = c ∧ c ∈ D) := by
      by_cases mem : w ∈ ({a,b} : Points)
      · simp only [mem_insert,mem_singleton] at mem; tauto
      have rest := mem_sdiff.mpr ⟨defi,mem⟩
      rw [s.rest] at rest
      rcases mem_insert.mp rest with rfl|e
      · right; right; refine ⟨rfl,(mem_union.mp wt).resolve_left ?_⟩
        simp only [base,mem_insert,mem_singleton] at mem ⊢
        tauto
      · exact (nd (mem_singleton.mp e ▸ wt)).elim
    have lx := low x xt (mem_erase.mp (h.hole_support hv (sub yt) mx)).2
    have ly := low y yt (mem_erase.mp (h.hole_support hv (sub xt) my)).2
    have ca : x = c → y = b := by
      intro eq
      rw [eq,s.missing_first h hv hc] at my
      exact (mem_insert.mp my).resolve_right (fun e => nd (mem_singleton.mp e ▸ yt))
    have cb : y = c → x = b := by
      intro eq
      rw [eq,s.missing_first h hv hc] at mx
      exact (mem_insert.mp mx).resolve_right (fun e => nd (mem_singleton.mp e ▸ xt))
    have comm := pair_comm x y
    split <;> simp only [mem_insert,mem_singleton] <;> grind
  · split
    · next m =>
      intro hp
      rcases mem_insert.mp hp with rfl|hp
      · exact ab
      rw [mem_singleton.mp hp]
      exact live _ (insert_subset (tr (by simp)) (singleton_subset_iff.mpr (mem_union_right _ m)))
        s.second (by simp only [Finset.Nonempty,mem_inter,mem_insert,mem_singleton]; grind)
    · intro hp; rw [mem_singleton.mp hp]; exact ab

end Sides

end A401266Lean
