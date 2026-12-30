
import A404254Lean.Visits

/-! The witness verifier. The tests are on increasing subsets, with
the largest index inspected first inside each pair or triple. -/
namespace A404254Lean.Graph
open Finset
variable {G : Graph} {s : Vertices} {i j n k : ℕ}

def fromRows (n : ℕ) (a : ℕ → ℕ → Prop) (no : ∀ i < n, ¬a i i)
    (sym : ∀ i < n, ∀ j < i, a i j ↔ a j i) : Graph where
  adj i j := i < n ∧ j < n ∧ a i j
  loop i h := no i h.1 h.2.2
  symm := by
    rintro i j ⟨p,q,e⟩
    refine ⟨q,p,?_⟩
    rcases lt_trichotomy i j with h|h|h
    · exact (sym j q i h).mpr e
    · subst j
      exact e
    · exact (sym i p j h).mp e

theorem row_exact (a : ℕ → ℕ → Prop) (no : ∀ i < n, ¬a i i)
    (sym : ∀ i < n, ∀ j < i, a i j ↔ a j i) (bound : ∀ i < n, ∀ j, a i j → j < n)
    (h : i < n) : (fromRows n a no sym).adj i j ↔ a i j :=
  ⟨fun e => e.2.2,fun e => ⟨h,bound i h j e,e⟩⟩

def join (G : Graph) (i j : ℕ) (e : i ≠ j) : Graph where
  adj x y := G.adj x y ∨ (x=i ∧ y=j) ∨ (x=j ∧ y=i)
  loop x := by
    rintro (h|⟨a,b⟩|⟨b,a⟩)
    · exact G.loop x h
    · exact e (a.symm.trans b)
    · exact e (a.symm.trans b)
  symm := by
    rintro x y (h|⟨a,b⟩|⟨a,b⟩)
    · exact .inl (G.symm h)
    · exact .inr (.inr ⟨b,a⟩)
    · exact .inr (.inl ⟨b,a⟩)

theorem join_exact (G : Graph) (e : i ≠ j) (x y : ℕ) :
    (G.join i j e).adj x y ↔ G.adj x y ∨ (x=i ∧ y=j) ∨ (x=j ∧ y=i) := Iff.rfl

def allPairs (G : Graph) (s : Vertices) :=
  ∀ i ∈ s, ∀ j ∈ s, j < i → G.adj i j

theorem allPairs_iff : G.allPairs s ↔ G.clique s := by
  constructor
  · intro a i hi j hj e
    rcases lt_or_gt_of_ne e with h|h
    · exact G.symm (a j hj i hi h)
    · exact a i hi j hj h
  · exact fun a _ hi _ hj e => a hi hj e.ne.symm

theorem verify_five : ¬someSubset n 5 G.allPairs ↔ G.free (range n) 5 := by
  rw [someSubset_iff,free_iff]
  simp only [allPairs_iff]

def anyTriple (G : Graph) (s : Vertices) :=
  ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, j < i ∧ k < j ∧ G.adj i j ∧ G.adj i k ∧ G.adj j k

theorem anyTriple_iff : G.anyTriple s ↔ G.tri s := by
  constructor
  · rintro ⟨i,a,j,b,k,c,_,_,e⟩
    exact ⟨i,a,j,b,k,c,e⟩
  · rintro ⟨i,a,j,b,k,c,x,y,z⟩
    rcases lt_or_gt_of_ne (ne x) with h|h
    · rcases lt_or_gt_of_ne (ne z) with q|q
      · exact ⟨k,c,j,b,i,a,q,h,G.symm z,G.symm y,G.symm x⟩
      rcases lt_or_gt_of_ne (ne y) with p|p
      · exact ⟨j,b,k,c,i,a,q,p,z,G.symm x,G.symm y⟩
      · exact ⟨j,b,i,a,k,c,h,p,G.symm x,z,y⟩
    · rcases lt_or_gt_of_ne (ne y) with q|q
      · exact ⟨k,c,i,a,j,b,q,h,G.symm y,G.symm z,x⟩
      rcases lt_or_gt_of_ne (ne z) with p|p
      · exact ⟨i,a,k,c,j,b,q,p,y,x,G.symm z⟩
      · exact ⟨i,a,j,b,k,c,h,p,x,y,z⟩

theorem verify_size :
    someSubset n k (fun w => ¬G.anyTriple w) ↔ k ≤ G.b (range n) := by
  rw [someSubset_iff]
  simp only [anyTriple_iff]
  constructor
  · rintro ⟨w,h,rfl,t⟩
    exact card_le_b h t
  · intro h
    obtain ⟨w,m,t,e⟩ := G.b_attained (range n)
    obtain ⟨u,q,c⟩ := exists_subset_card_eq (s:=w) (n:=k) (by omega)
    exact ⟨u,Subset.trans q m,c,fun a => t (tri_mono q a)⟩

theorem verify_stop : ((∀ j ≤ k, someSubset n j (fun w => ¬G.anyTriple w)) ∧
    (k = n ∨ ¬someSubset n (k+1) (fun w => ¬G.anyTriple w))) ↔ k = G.b (range n) := by
  have h := G.b_le_card (range n)
  rw [card_range] at h
  simp only [verify_size]
  constructor
  · rintro ⟨b,z⟩
    have := b k le_rfl
    omega
  · intro e
    exact ⟨fun _ q => q.trans_eq e,.inr (by omega)⟩

end A404254Lean.Graph
