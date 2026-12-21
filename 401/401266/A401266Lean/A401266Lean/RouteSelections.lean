import A401266Lean.PairMasks
import A401266Lean.CheckOrders

/-! A combination of unused internal pairs and two ordered anchor partners.
Combinations are indexed by their underlying subset, so their order of
presentation does not affect which choices are available. -/

namespace A401266Lean.RouteSelections
open Finset IndexMasks SevenRoutes

abbrev Pick := Family × ℕ × ℕ
abbrev Grid := Pick × Pick × Pick

def edges (a b : ℕ) (p : Pick) : Family :=
  insert {a,p.2.1} (insert {b,p.2.2} p.1)

def choices (X : Points) (E : Family) (d w : ℕ) : Finset Pick :=
  (E.powersetCard d ×ˢ X ×ˢ X).filter fun p =>
    let n := ∑ q ∈ p.1, mask q
    ((range w).filter fun i => n.testBit i).card = 2*d ∧
      n.testBit p.2.1 = false ∧ n.testBit p.2.2 = false ∧ p.2.1 ≠ p.2.2

variable {X Y V : Points} {H : Family} {p q : Pick} {t : Grid}
  {a b c d w k i j : ℕ}

theorem mem_choices (bound : X ⊆ range w) :
    p ∈ choices X (unused H X) d w ↔
    p.1 ⊆ unused H X ∧ p.1.card = d ∧ p.2.1 ∈ X ∧ p.2.2 ∈ X ∧ PairsOn X p.1 ∧
      p.2.1 ∉ p.1.biUnion id ∧ p.2.2 ∉ p.1.biUnion id ∧ p.2.1 ≠ p.2.2 := by
  simp only [choices,mem_filter,mem_product,mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨sub,sz⟩,l,r⟩,cnt,u,v,ne⟩
    have pair := fun z (hz : z ∈ p.1) => mem_powersetCard.mp (mem_filter.mp (sub hz)).1
    have m := (pair_sum_iff bound (fun z hz => (pair z hz).1)
      (fun z hz => (pair z hz).2)).mp (sz.symm ▸ cnt)
    exact ⟨sub,sz,l,r,m,(available m _).mp u,(available m _).mp v,ne⟩
  · rintro ⟨sub,sz,l,r,m,u,v,ne⟩
    exact ⟨⟨⟨sub,sz⟩,l,r⟩,by rw [← sz]; exact (pair_sum_iff bound m.sub m.size).mpr m,
      (available m _).mpr u,(available m _).mpr v,ne⟩

theorem route_selected (s : Sides V H a b c d X Y) (h : System V H)
    (hv : V.card = 23) (hc : H.card = 83) (bound : X ⊆ range w) (hi : i ∈ Y) :
    ∃ p ∈ choices X (unused (restrict H X) X) (degree (restrict H Y) i) w,
      row H (base a b X) i = edges a b p := by
  obtain ⟨m,sub,sz,l,hl,r,hr,u,v,ne,e⟩ := s.route_choice h hv hc hi
  exact ⟨(row H X i,l,r),(mem_choices bound).mpr ⟨sub,sz,hl,hr,m,u,v,ne⟩,e⟩

/-- The list records either order of visiting the same unused pairs. -/
def tail (L : List Points) (M : Family) :=
  (L.filter fun q => decide (q ∈ M)).map mask

def encodeRow (L : List Points) (p : Pick) : Code :=
  ⟨2 ^ p.2.1, 2 ^ p.2.2, tail L p.1⟩

def table (L : List Points) (t : Grid) : Table :=
  ⟨encodeRow L t.1, encodeRow L t.2.1, encodeRow L t.2.2⟩

def grids (X : Points) (L : List Points) (k w : ℕ) :=
  choices X L.toFinset 1 w ×ˢ choices X L.toFinset (if k = 4 then 1 else 2) w ×ˢ
    choices X L.toFinset 2 w

variable {L R : List Points}

theorem tail_perm (perm : L.Perm R) (M : Family) : (tail L M).Perm (tail R M) :=
  (perm.filter _).map _

theorem tail_length (nd : L.Nodup) (sub : p.1 ⊆ L.toFinset) :
    (tail L p.1).length = p.1.card := by
  rw [tail,List.length_map,← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter]
  congr 1
  ext z
  simp only [mem_filter,decide_eq_true_eq]
  exact and_iff_right_of_imp (fun hz => sub hz)

end A401266Lean.RouteSelections
