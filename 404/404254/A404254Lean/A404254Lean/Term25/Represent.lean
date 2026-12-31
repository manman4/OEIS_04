import A404254Lean.Term25.Growth
import A404254Lean.Term25.Fourteen
import A404254Lean.Keys

/-! Growth up to relabeling. A catalogue may retain several copies of a class. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G H J : Graph} {s : Vertices} {v k : ℕ} {f g : ℕ → ℕ}

theorem compose (r : Relabel G H s f) (q : Relabel H J (s.image f) g) :
    Relabel G J s (g ∘ f) := by
  refine ⟨fun _ m _ p e => r.inj m p (q.inj (mem_image_of_mem _ m) (mem_image_of_mem _ p) e),?_⟩
  intro x m y p
  exact (q.edge _ (mem_image_of_mem _ m) _ (mem_image_of_mem _ p)).trans (r.edge x m y p)

theorem alpha_move (r : Relabel G H s f) (a : G.alphaLE s k) : H.alphaLE (s.image f) k := by
  intro u t i
  obtain ⟨w,b,rfl⟩ := Relabel.lift_subset t
  rw [(r.sub b).size]
  exact a _ b ((r.sub b).independent.mp i)

theorem cap_move (r : Relabel G H s f) (h : Cap G s k) : Cap H (s.image f) k := by
  intro i hi
  obtain ⟨x,m,rfl⟩ := mem_image.mp hi
  rw [r.degree m]
  exact h _ m

theorem family_move (r : Relabel G H s f) (h : Family G s) : Family H (s.image f) := by
  refine ⟨alpha_move r h.alpha,?_,cap_move r h.cap⟩
  intro i m
  obtain ⟨x,p,rfl⟩ := mem_image.mp m
  rw [r.neighbours p]
  exact cap_move (r.sub (G.nbr_subset s x)) (h.one x p)

theorem rest_move (r : Relabel G H s f) (h : RFamily G s) : RFamily H (s.image f) :=
  ⟨r.forbidden.mpr h.free,alpha_move r h.alpha,cap_move r h.cap⟩

abbrev Class := Graph → Vertices → Prop
def Represented (C : Class) (G : Graph) (s : Vertices) :=
  ∃ H f, Relabel G H s f ∧ C H (s.image f)

structure Steps (P C : Class) (limit : ℕ) : Prop where
  base : ∀ G s, P G s → s.card = 1 → Represented C G s
  grow : ∀ H t, C H t → t.card < limit →
    ∃ z ∉ t, ∀ X ⊆ t, P (H.attach z X) (insert z t) → Top (H.attach z X) (insert z t) z →
      Represented C (H.attach z X) (insert z t)

theorem induction_cover {P C : Class} (l : Steps P C k)
    (sub : ∀ {G s t}, P G s → t ⊆ s → P G t)
    (move : ∀ {G H s f}, Relabel G H s f → P G s → P H (s.image f))
    (a : P G s) (m : 1 ≤ s.card) (n : s.card ≤ k) : Represented C G s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases one : s.card = 1
    · exact l.base G s a one
    obtain ⟨v,h,d⟩ := exists_max_image s (fun i => (G.nbr s i).card) (card_pos.mp m)
    have e := card_erase_of_mem h
    obtain ⟨H,f,r,c⟩ := ih _ (erase_ssubset h) (sub a (erase_subset ..)) (by omega) (by omega)
    obtain ⟨z,o,step⟩ := l.grow H _ c (by rw [r.size]; omega)
    obtain ⟨g,_,eq,b,j⟩ := extend_relabel r (notMem_erase v s) o
    rw [insert_erase h] at b j
    have top : Top (H.attach z ((G.nbr (s.erase v) v).image f)) (s.image g) (g v) := by
      unfold Top
      rw [b.degree h]
      exact cap_move b d
    rw [eq,j] at top
    have a' := move b a
    rw [j] at a'
    obtain ⟨J,u,q,t⟩ := step _ (image_subset_image (G.nbr_subset ..)) a' top
    rw [← j] at q t
    exact ⟨J,u ∘ g,compose b q,by rwa [← image_image]⟩

theorem t_cover {C : Class} (l : Steps Family C 16) (a : Family G s)
    (m : 1 ≤ s.card) (n : s.card ≤ 16) : Represented C G s :=
  induction_cover l Family.sub family_move a m n

theorem r_cover {C : Class} (l : Steps RFamily C 10) (a : RFamily G s)
    (m : 1 ≤ s.card) (n : s.card ≤ 10) : Represented C G s :=
  induction_cover l RFamily.sub rest_move a m n

theorem empty_level {C : Class} (l : Steps Family C 16)
    (e : ∀ G s, s.card = 16 → ¬C G s) : EmptySixteen := by
  intro G s n h
  obtain ⟨J,f,r,c⟩ := t_cover l h (by omega) n.le
  exact e J _ (r.size.trans n) c

end A404254Lean.Term25
