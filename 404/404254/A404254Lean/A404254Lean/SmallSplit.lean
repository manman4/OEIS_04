import A404254Lean.CycleOrder

/-! An independent set with at most two vertices left suffices for a
bipartition in a triangle-free graph. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s u : Vertices} {x y : ℕ}

def splitInTwo (G : Graph) (s : Vertices) :=
  ∃ A B : Vertices, A ∪ B = s ∧ Disjoint A B ∧ G.indep A ∧ G.indep B

theorem split_remaining (t : ¬G.tri s) (sub : u ⊆ s) (ind : G.indep u)
    (b : (s \ u).card ≤ 2) : G.splitInTwo s := by
  by_cases d : G.indep (s \ u)
  · exact ⟨u,s \ u,union_sdiff_of_subset sub,disjoint_sdiff_self_right,ind,d⟩
  unfold indep at d
  push Not at d
  obtain ⟨x,m,y,n,e⟩ := d
  have eq : ({x,y} : Vertices) = s \ u :=
    eq_of_subset_of_card_le (insert_subset m (singleton_subset_iff.mpr n))
      (by simpa [ne e] using b)
  obtain ⟨xs,xu⟩ := mem_sdiff.mp m
  obtain ⟨ys,yu⟩ := mem_sdiff.mp n
  have su := G.nbr_subset u x
  refine ⟨insert x (u \ G.nbr u x), insert y (G.nbr u x),?_,?_,?_,?_⟩
  · have h : ({x,y} : Vertices) ∪ u = s := by rw [eq,sdiff_union_of_subset sub]
    rw [insert_union,union_insert,sdiff_union_of_subset su]
    simpa only [insert_union,empty_union,singleton_union] using h
  · refine disjoint_left.mpr ?_
    intro i l r
    rcases mem_insert.mp l with rfl|l <;> rcases mem_insert.mp r with rfl|r
    · exact ne e rfl
    · exact xu (su r)
    · exact yu (mem_sdiff.mp l).1
    · exact (mem_sdiff.mp l).2 r
  · apply indep_insert (indep_sub sdiff_subset ind)
    exact fun i m' z => (mem_sdiff.mp m').2 (mem_filter.mpr ⟨(mem_sdiff.mp m').1,z⟩)
  · apply indep_insert (indep_sub su ind)
    intro i m' z
    exact t ⟨x,xs,y,ys,i,sub (su m'),e,(mem_filter.mp m').2,z⟩

theorem small_split (t : ¬G.tri s) (n : s.card ≤ 5) :
    (∃ x, G.CycleOrder s 4 x) ∨ G.splitInTwo s := by
  by_cases h : G.alphaLE s 2
  · by_cases c : s.card = 5
    · exact .inl ((show G.SmallRegular s from ⟨by omega,fun _ => five_regular t h c,t⟩).cycle_order
        (by decide) c)
    right
    by_cases b : s.card ≤ 2
    · exact split_remaining (u:=∅) t (empty_subset _) (by simp [indep]) (by simpa)
    obtain ⟨i,hi,j,hj,d,e⟩ := exists_nonedge (free_three_iff.mpr t) (by omega)
    have su : ({i,j} : Vertices) ⊆ s := by simp [insert_subset_iff,hi,hj]
    apply split_remaining t su (indep_pair e)
    rw [card_sdiff_of_subset su]
    simp [d]; omega
  right
  unfold alphaLE at h
  push Not at h
  obtain ⟨u,su,i,c⟩ := h
  apply split_remaining t su i
  rw [card_sdiff_of_subset su]
  omega

theorem small_side_cover (h : G.splitInTwo s) (n : s.card ≤ 5) :
    ∃ A ⊆ s, A.card ≤ 2 ∧ G.indep (s \ A) := by
  obtain ⟨A,B,rfl,d,i,j⟩ := h
  rw [card_union_of_disjoint d] at n
  by_cases e : A.card ≤ 2
  · exact ⟨A,subset_union_left,e,indep_sub (fun _ m =>
      (mem_union.mp (mem_sdiff.mp m).1).resolve_left (mem_sdiff.mp m).2) j⟩
  exact ⟨B,subset_union_right,by omega,indep_sub (fun _ m =>
    (mem_union.mp (mem_sdiff.mp m).1).resolve_right (mem_sdiff.mp m).2) i⟩

/-- A walk in the induced subgraph on s, starting at x. -/
inductive Steps (G : Graph) (s : Vertices) (x : ℕ) : ℕ → ℕ → Prop
  | start (m : x ∈ s) : Steps G s x 0 x
  | next {k y z} (w : Steps G s x k y) (m : z ∈ s) (e : G.adj y z) :
      Steps G s x (k+1) z

theorem walk_side {A B : Vertices} (a : A ∪ B = s) (i : G.indep A)
    (j : G.indep B) (m : x ∈ A) {k : ℕ} (w : G.Steps s x k y) :
    (k % 2 = 0 ∧ y ∈ A) ∨ (k % 2 = 1 ∧ y ∈ B) := by
  induction w with
  | start => exact .inl ⟨rfl,m⟩
  | next _ h e ih =>
    rw [← a,mem_union] at h
    rcases ih with ⟨_,l⟩|⟨_,l⟩
    · exact .inr ⟨by omega,h.resolve_left (fun t => i l t e)⟩
    · exact .inl ⟨by omega,h.resolve_right (fun t => j l t e)⟩

theorem distance_parity (t : ¬G.tri s) (n : s.card ≤ 5)
    (no : ¬∃ f, G.CycleOrder s 4 f) {r : ℕ}
    (u : ∃ k, G.Steps s r k x) (v : ∃ k, G.Steps s r k y) (e : G.adj x y) :
    Nat.find u % 2 ≠ Nat.find v % 2 := by
  obtain ⟨A,B,a,_,i,j⟩ := (small_split t n).resolve_left no
  have g : r ∈ s := by
    obtain ⟨k,w⟩ := u
    clear e
    induction w with
    | start m => exact m
    | next _ _ _ ih => exact ih
  have diff : ∀ C D : Vertices, C ∪ D = s → G.indep C → G.indep D → r ∈ C →
      Nat.find u % 2 ≠ Nat.find v % 2 := by
    intro C D eq f h m q
    rcases walk_side eq f h m (Nat.find_spec u) with ⟨_,c⟩|⟨_,c⟩ <;>
      rcases walk_side eq f h m (Nat.find_spec v) with ⟨_,d⟩|⟨_,d⟩
    · exact f c d e
    · omega
    · omega
    exact h c d e
  rw [← a,mem_union] at g
  exact g.elim (diff A B a i j) (diff B A ((union_comm ..).trans a) j i)

theorem five_or_cover (t : ¬G.tri s) (n : s.card ≤ 5) :
    (∃ x, G.CycleOrder s 4 x) ∨
      (G.splitInTwo s ∧ ∃ A ⊆ s, A.card ≤ 2 ∧ G.indep (s \ A)) := by
  rcases small_split t n with h|h
  · exact .inl h
  exact .inr ⟨h,small_side_cover h n⟩

end A404254Lean.Graph
