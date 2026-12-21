import A401266Lean.EverySize

/-! Rows are numbered by distinct indices. The search may skip indices up to the next selected one. The suffix must be long enough, and its first chosen row must avoid all previously used edges. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace RowClique
open RowSearch
variable {r : ℕ → Family} {A S : Points} {k n : ℕ} {U₀ : Family}

def suffix (A : Points) (i : ℕ) := A.filter fun j => i ≤ j
def later (A : Points) (i : ℕ) := A.filter fun j => i < j

inductive Select (r : ℕ → Family) : Points → Family → ℕ → Prop where
  | stop {A used} : Select r A used 0
  | take {A used n i} (here : i ∈ A) (room : n+1 ≤ (suffix A i).card)
      (ok : Disjoint (r i) used)
      (more : Select r (later A i) (used ∪ r i) n) : Select r A used (n+1)

theorem select_iff :
    Select r A U₀ n ↔
      ∃ S ⊆ A, S.card = n ∧ Compatible r S ∧ ∀ i ∈ S, Disjoint (r i) U₀ := by
  induction n generalizing A U₀ with
  | zero =>
    exact ⟨fun _ => ⟨∅,empty_subset _,rfl,by simp [Compatible],by simp⟩,fun _ => .stop⟩
  | succ n ih =>
    constructor
    · intro t
      cases t with
      | @take _ _ _ i here _ ok more =>
        obtain ⟨S,sa,sz,cs,sep⟩ := ih.mp more
        have ne : i ∉ S := fun m => lt_irrefl _ (mem_filter.mp (sa m)).2
        refine ⟨insert i S,insert_subset here (sa.trans (filter_subset _ _)),
          by rw [card_insert_of_notMem ne,sz],?_,?_⟩
        · intro x hx y hy neq
          rcases mem_insert.mp hx with rfl|xm
          · exact (disjoint_union_right.mp (sep _ ((mem_insert.mp hy).resolve_left
              (Ne.symm neq)))).2.symm
          rcases mem_insert.mp hy with rfl|ym
          · exact (disjoint_union_right.mp (sep _ xm)).2
          exact cs _ xm _ ym neq
        · intro j hj
          rcases mem_insert.mp hj with rfl|m
          · exact ok
          exact (disjoint_union_right.mp (sep _ m)).1
    · rintro ⟨S,sa,sz,cs,sep⟩
      have pos := card_pos.mp (show 0 < S.card by omega)
      let i := S.min' pos
      have mem : i ∈ S := min'_mem _ pos
      have lo : S ⊆ suffix A i := fun j m => mem_filter.mpr ⟨sa m,min'_le _ _ m⟩
      refine .take (sa mem) (sz ▸ card_le_card lo) (sep i mem)
        (ih.mpr ⟨S.erase i,?_,by rw [card_erase_of_mem mem,sz]; omega,?_,?_⟩)
      · intro j hj
        obtain ⟨ne,jm⟩ := mem_erase.mp hj
        exact mem_filter.mpr ⟨sa jm,lt_of_le_of_ne (min'_le _ _ jm) ne.symm⟩
      · exact fun _ hx _ hy => cs _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2
      · intro j hj
        obtain ⟨ne,jm⟩ := mem_erase.mp hj
        exact disjoint_union_right.mpr ⟨sep _ jm,cs j jm i mem ne⟩

theorem selection (need : (targets V H k).Nonempty)
    (allRows : ∀ M, LeastMatching.Visit (unused H V) V (targets V H k) M ↔
      ∃ i ∈ A, r i = M) :
    Select r A ∅ n ↔ Pack V H k n := by
  obtain ⟨m,b⟩ := compute r A
  rw [b.packing need allRows,select_iff]
  obtain ⟨⟨S,sa,cs,sz⟩,upper⟩ := b.sound
  constructor
  · rintro ⟨U,su,rfl,cu,_⟩
    exact upper _ su cu
  · intro le
    obtain ⟨T,st,ct⟩ := exists_subset_card_eq (s := S) (n := n) (by omega)
    exact ⟨T,st.trans sa,ct,fun _ m _ u => cs _ (st m) _ (st u),by simp⟩

end RowClique

end A401266Lean
