import A401266Lean.OuterRows
import A401266Lean.TenGroups

/-! Removing the isolated block from a ten-point six-block side leaves two disjoint triples and a centre paired across them. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
variable {z : ℕ}

structure TwinGroups (Y : Points) (G : Family) (D : Points) (z : ℕ) (P Q : Points) : Prop where
  iso : Isolated G D
  center : z ∈ Y \ D
  high : degree (restrict G (Y \ D)) z = 3
  left : P ∈ restrict G (Y \ D)
  right : Q ∈ restrict G (Y \ D)
  sep : Disjoint P Q
  union : P ∪ Q = (Y \ D).erase z
  near : neighbors (restrict G (Y \ D)) (Y \ D) z = P ∪ Q
  across : ∀ p ∈ row G (Y.erase z) z, (p ∩ P).Nonempty ∧ (p ∩ Q).Nonempty
  low : ∀ w ∈ P ∪ Q, degree (restrict G (Y \ D)) w = 2

theorem System.isolated_degree (h : System V H) (hi : Isolated H D) (hx : x ∉ D) :
    degree (restrict H (V \ D)) x = degree H x := by
  rw [h.remove_isolated hi]
  unfold degree
  congr 1
  ext t
  simp only [mem_filter,mem_erase]
  grind

theorem System.twin_groups (h : System V H) (hv : V.card = 10) (ha : alpha V H ≤ 6)
    (hc : H.card = 6) : ∃ D z P Q, TwinGroups V H D z P Q := by
  obtain ⟨z,hz,dz,g,P,hp,Q,hq,ne,eq,un,across,D,hd,miss,iso⟩ := h.ten_structure hv ha hc
  have zn : z ∉ D := fun he => notMem_erase _ _ ((mem_restrict.mp hd).2 he)
  have zc := mem_sdiff.mpr ⟨hz,zn⟩
  have high := (h.isolated_degree iso zn).trans dz
  have pal : Disjoint P Q := g.sep hp hq ne
  have inW (U : Points) (hu : U ∈ restrict H (V.erase z)) (hm : U ∈ reached
      (restrict H (V.erase z)) (row H (V.erase z) z)) : U ∈ restrict H (V \ D) := by
    rw [h.remove_isolated iso]
    exact mem_erase.mpr ⟨fun e => miss (e ▸ hm),(mem_restrict.mp hu).1⟩
  have pw := inW P hp (by rw [eq]; simp)
  have qw := inW Q hq (by rw [eq]; simp)
  have sz : (V \ D).card = 7 := by rw [card_sdiff_of_subset (h.inside _ iso.1),hv,h.triple _ iso.1]
  have union : P ∪ Q = (V \ D).erase z := by
    have sp := union_subset (mem_restrict.mp pw).2 (mem_restrict.mp qw).2
    have se := union_subset (mem_restrict.mp hp).2 (mem_restrict.mp hq).2
    apply eq_of_subset_of_card_le (fun w hw => mem_erase.mpr ⟨(mem_erase.mp (se hw)).1,sp hw⟩)
    rw [card_union_of_disjoint pal,g.sys.triple _ hp,g.sys.triple _ hq,card_erase_of_mem zc,sz]
  have near : neighbors (restrict H (V \ D)) (V \ D) z = P ∪ Q := by
    rw [union]
    apply eq_of_subset_of_card_le ((h.restrictTo (V \ D)).row_pairs (notMem_erase z (V \ D))).union_sub
    change _ ≤ (neighbors (restrict H (V \ D)) (V \ D) z).card
    rw [(h.restrictTo _).neighbor_card,high,card_erase_of_mem zc,sz]
  refine ⟨D,z,P,Q,iso,zc,high,pw,qw,pal,union,near,across,?_⟩
  intro w hw
  have wm := mem_erase.mp (union ▸ hw : w ∈ (V \ D).erase z)
  have hn : w ∈ neighbors H V z := by unfold neighbors; rwa [un]
  have iso' : ∀ p ∈ restrict H (V.erase z), Isolated (restrict H (V.erase z)) p :=
    fun p h1 => ⟨h1,fun _ h2 n => g.sep h1 h2 n.symm⟩
  have val : degree (restrict H (V.erase z)) w = 1 :=
    (mem_union.mp hw).elim (fun e => (iso' _ hp).one e) (fun e => (iso' _ hq).one e)
  have de := h.degree_erase wm.1
  rw [val,if_pos hn] at de
  rw [h.isolated_degree iso (mem_sdiff.mp wm.2).2,← de]

end A401266Lean
