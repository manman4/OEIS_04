import A404254Lean.Term25.HighRest
import A404254Lean.CycleOrder

/-! The last five-pair obstruction. The target relation may have loops. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s : Vertices} {i x y z : ℕ}

theorem exhausted (m : x ∈ s) (p : y ∈ s) (q : z ∈ s) (r : i ∈ s)
    (e : G.adj x y) (f : G.adj x z) (d : y ≠ z) (u : i ≠ y) (v : i ≠ z)
    (reg : ∀ j ∈ s, (G.nbr s j).card = 2) : ¬G.adj x i := by
  intro a
  have l := card_le_card (show ({i,y,z} : Vertices) ⊆ G.nbr s x from
    insert_subset (mem_filter.mpr ⟨r,a⟩) (insert_subset (mem_filter.mpr ⟨p,e⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨q,f⟩))))
  rw [triple_card u v d,reg _ m] at l
  omega

theorem five_cycle (n : s.card = 5) (reg : ∀ i ∈ s, (G.nbr s i).card = 2) :
    ∃ f, G.CycleOrder s 4 f := by
  refine SmallRegular.cycle_order ⟨by omega,reg,?_⟩ (by decide) n
  rintro ⟨x,m,y,p,z,q,e,f,g⟩
  let U := s \ {x,y,z}
  have c : U.card = 2 := by
    unfold U
    rw [card_sdiff_of_subset (show ({x,y,z} : Vertices) ⊆ s by simp [insert_subset_iff,m,p,q]),
      triple_card (Graph.ne e) (Graph.ne f) (Graph.ne g),n]
  obtain ⟨i,h⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨r,o⟩ := mem_sdiff.mp h
  simp only [mem_insert,mem_singleton,not_or] at o
  have sub : G.nbr s i ⊆ U.erase i := by
    intro j t
    obtain ⟨a,b⟩ := mem_filter.mp t
    refine mem_erase.mpr ⟨(Graph.ne b).symm,mem_sdiff.mpr ⟨a,?_⟩⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact exhausted m p q r e f (Graph.ne g) o.2.1 o.2.2 reg (G.symm b)
    · exact exhausted p m q r (G.symm e) g (Graph.ne f) o.1 o.2.2 reg (G.symm b)
    · exact exhausted q m p r (G.symm f) (G.symm g) (Graph.ne e) o.1 o.2.1 reg (G.symm b)
  have l := card_le_card sub
  rw [card_erase_of_mem h,c,reg i r] at l
  omega

def Coloring {α : Type} (R : α → α → Prop) (color : α → Bool) :=
  ∀ x y, R x y → color x ≠ color y

theorem no_loop {α : Type} {R : α → α → Prop} {color : α → Bool}
    (h : Coloring R color) (a : α) : ¬R a a := fun e => h _ _ e rfl

theorem no_five_map {α : Type} {R : α → α → Prop} {color : α → Bool}
    (n : s.card = 5) (reg : ∀ i ∈ s, (G.nbr s i).card = 2)
    (h : Coloring R color) (f : ℕ → α) (map : ∀ i ∈ s, ∀ j ∈ s, G.adj i j → R (f i) (f j)) :
    False := by
  obtain ⟨p,t⟩ := five_cycle n reg
  let c := fun i => color (f (p i))
  have e (i) (m : i < 4) : c i ≠ c (i+1) :=
    h _ _ (map _ (t.mem i m.le) _ (t.mem (i+1) m)
      ((t.adj _ m.le _ m).mpr (.inl rfl)))
  have l : c 4 ≠ c 0 := h _ _ (map _ (t.mem 4 le_rfl) _ (t.mem 0 (by decide))
    ((t.adj 4 le_rfl 0 (by decide)).mpr (by decide)))
  have flip' (a b d : Bool) (ab : a ≠ b) (bd : b ≠ d) : a = d := by
    cases a <;> cases b <;> cases d <;> first | rfl | exact (ab rfl).elim | exact (bd rfl).elim
  exact l ((flip' _ _ _ (e 0 (by decide)) (e 1 (by decide))).trans
    (flip' _ _ _ (e 2 (by decide)) (e 3 (by decide)))).symm

end A404254Lean.Term25
