import A401266Lean.SearchMaximum
import A401266Lean.LeaveCycle
import A401266Lean.Relabel

/-! The point ranks are injective only on the listed vertices. Extend them outside that set before transporting the system. The ordered-pair check uses each triple once, with its six orders. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace IncreasingSearch

def UniqueThird (H : Family) : Prop :=
  ∀ x y i j : ℕ, x ≠ y → insert i ({x,y} : Points) ∈ H →
    insert j ({x,y} : Points) ∈ H → i = j

theorem ordered_iff (sub : ∀ t ∈ H, t ⊆ V) (size : ∀ t ∈ H, t.card = 3) :
    UniqueThird H ↔ System V H := by
  constructor
  · intro check
    refine ⟨sub,size,linear_iff_unique_pair.mpr ?_⟩
    intro p cp t ht u hu pt pu
    have decomp {q : Points} (hq : q ∈ H) (pq : p ⊆ q) : ∃ x, q = insert x p := by
      obtain ⟨x,eq⟩ := card_eq_one.mp (show (q \ p).card = 1 by
        rw [card_sdiff_of_subset pq,size _ hq,cp])
      have e := sdiff_union_of_subset pq
      rw [eq,singleton_union] at e
      exact ⟨x,e.symm⟩
    obtain ⟨i,rfl⟩ := decomp ht pt
    obtain ⟨j,rfl⟩ := decomp hu pu
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp cp
    rw [check _ _ _ _ ne ht hu]
  · exact fun h _ _ _ _ ne hi hj => h.same_third ne hi hj

def extendRanks (V : Points) (rank : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x ∈ V then rank x else V.card + x

theorem ranks {r : ℕ → ℕ} (h : System V H) (inj : Set.InjOn r V)
    (num : V.image r = range V.card) :
    System (range V.card) (rename r H) ∧ alpha (range V.card) (rename r H) = alpha V H := by
  have low {x : ℕ} (hx : x ∈ V) : r x < V.card :=
    mem_range.mp (num ▸ (mem_image_of_mem r hx : r x ∈ V.image r))
  have all : Function.Injective (extendRanks V r) := by
    intro i j e
    unfold extendRanks at e
    split_ifs at e with hi hj hj
    · exact inj hi hj e
    · have := low hi
      omega
    · have := low hj
      omega
    · omega
  have img {p : Points} (s : p ⊆ V) : p.image (extendRanks V r) = p.image r :=
    image_congr fun x hx => if_pos (s hx)
  have points := (img (Subset.rfl : V ⊆ V)).trans num
  have blocks : rename (extendRanks V r) H = rename r H :=
    image_congr fun t ht => img (h.inside t ht)
  rw [← points,← blocks]
  exact ⟨h.renameBy all,alpha_rename all⟩

theorem rank_maximum {r : ℕ → ℕ} {k : ℕ} (h : System V H) (inj : Set.InjOn r V)
    (num : V.image r = range V.card) :
    let W := range V.card
    let G := rename r H
    UniqueThird G ∧
    ((Bound G k ∅ W ∧ ∃ T l, Trace G ∅ W k T l) ↔ alpha V H = k) ∧
    (Bound G k ∅ W → f V.card ≤ k) := by
  obtain ⟨g,e⟩ := ranks h inj num
  refine ⟨(ordered_iff g.inside g.triple).mpr g,?_,?_⟩
  · rw [← e]
    exact (maximum_iff g).symm
  · intro b
    apply (f_le_alpha h).trans
    rw [← e]
    exact alpha_le.mpr fun T s f => b.sound (empty_subset T) (sdiff_subset.trans s) f

end IncreasingSearch

end A401266Lean
