import A404254Lean.Term25.LoopLinks

/-! Two independent finite inputs. The outside census supplies a required
pattern, the inside table supplies an upper bound and a bipartite graph. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s H M : Vertices} {v : ℕ}

noncomputable def patterns (G : Graph) (M C : Vertices) :=
  (M \ C).image (G.nbr C)

noncomputable def howMany (A : Finset Vertices) (k : ℕ) :=
  (A.filter fun P => P.card = k).card

def FourClique (G : Graph) (M C : Vertices) := C ⊆ M ∧ C.card = 4 ∧ G.clique C

def SplitPair (G : Graph) (M P Q : Vertices) :=
  FourClique G M (P ∪ Q) ∧ Disjoint P Q ∧ P.card = 2 ∧ Q.card = 2 ∧
    ∅ ∈ patterns G M (P ∪ Q) ∧ P ∈ patterns G M (P ∪ Q) ∧ Q ∈ patterns G M (P ∪ Q)

def OutsideCensus := ∀ (G : Graph) (M : Vertices), M.card = 10 → G.free M 5 → G.alphaLE M 2 →
  (∃ C, FourClique G M C ∧ (2 ≤ howMany (patterns G M C) 3 ∨ 6 ≤ howMany (patterns G M C) 2)) ∨
  ∃ (T : Graph) (S : Vertices) (pairs : ℕ → Vertices), S.card = 5 ∧
    (∀ i ∈ S, (T.nbr S i).card = 2) ∧
    ∀ i ∈ S, ∀ j ∈ S, T.adj i j → SplitPair G M (pairs i) (pairs j)

def TableEdge (G : Graph) (M : Vertices) (allow : Vertices → Finset Vertices)
    (P Q : Vertices) :=
  FourClique G M (P ∪ Q) ∧ Disjoint P Q ∧ P.card = 2 ∧ Q.card = 2 ∧
    ∅ ∈ allow (P ∪ Q) ∧ P ∈ allow (P ∪ Q) ∧ Q ∈ allow (P ∪ Q)

def Trial (G : Graph) (H C : Vertices) (x : ℕ) :=
  View G H (insert x C) ∧ LocalRows G H (insert x C) ∧ Scanned G H C x

def InsideTable := ∀ (G : Graph) (H M : Vertices), H.card = 14 → Inside G H → SeesTwo G H →
  M.card = 10 → Disjoint H M →
  ∃ (allow : Vertices → Finset Vertices) (row : ℕ → ℕ),
    (∀ C, FourClique G M C → ∀ x ∈ M \ C, Trial G H C x → G.nbr C x ∈ allow C) ∧
    (∀ C, FourClique G M C → howMany (allow C) 3 < 2 ∧ howMany (allow C) 2 < 6) ∧
    ∃ color, Coloring (Projected (TableEdge G M allow) row) color

theorem no_pattern_table (out : OutsideCensus) (tab : InsideTable)
    (k : H.card = 14) (i : Inside G H) (see : SeesTwo G H) (n : M.card = 10)
    (dis : Disjoint H M) (f : G.free M 5) (a : G.alphaLE M 2)
    (views : ∀ C, FourClique G M C → ∀ x ∈ M \ C, Trial G H C x) : False := by
  obtain ⟨allow,row,hit,bound,bip⟩ := tab G H M k i see n dis
  have cover (C) (c : FourClique G M C) : patterns G M C ⊆ allow C :=
    (required_patterns (fun x h => hit C c x h (views C c x h))).1
  rcases out G M n f a with ⟨C,c,r⟩|⟨T,S,pairs,size,reg,edges⟩
  · have mono (l : ℕ) : howMany (patterns G M C) l ≤ howMany (allow C) l :=
      card_le_card (filter_subset_filter _ (cover C c))
    obtain ⟨p,q⟩ := bound C c
    exact r.elim (fun h => (not_le.mpr p) (h.trans (mono _)))
      (fun h => (not_le.mpr q) (h.trans (mono _)))
  refine projection_obstruction size reg pairs row (TableEdge G M allow) ?_ bip
  intro x h y j e
  obtain ⟨c,d,p,q,l,r,t⟩ := edges x h y j e
  exact ⟨c,d,p,q,cover _ c l,cover _ c r,cover _ c t⟩

theorem cap_thirteen (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (cap : Cap G s 14) (seven : NoHighSeven) (six : NoHighSix)
    (out : OutsideCensus) (tab : InsideTable) : Cap G s 13 := by
  intro v m
  by_contra! h
  have c : (G.nbr s v).card = 14 := le_antisymm (cap v m) h
  have na : G.alphaLE (G.miss s v) 2 := no_center_four m
    (fun I u j => (not_le.mpr h) (high_in_four b a n cap seven six m I u j))
  apply no_pattern_table out tab c (b.slice m (Subset.refl _)).1 (a.sub (G.nbr_subset ..))
    (high_size m n c) (partition G m).2.1 (free_sub (G.miss_subset ..) b.free) na
  intro C t x l
  have sub := insert_subset (mem_sdiff.mp l).1 t.1
  exact ⟨view_of_high b a n cap seven six m c na sub,local_rows b a m sub,
    scan_fifth b a m l t.1 t.2.1 t.2.2⟩

end A404254Lean.Term25
