import A404254Lean.Term25.Outside
import A404254Lean.Term25.Across
import A404254Lean.Term25.HighRest
import A404254Lean.Term25.Twelve

/-! Small restrictions sufficient in the high-degree branch with a center
in an independent four. The outside part has seven or six vertices only. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s H D J C : Vertices} {v x y : ℕ}

structure SmallHigh (G : Graph) (H D : Vertices) : Prop where
  size : H.card = 14
  inside : Inside G H
  indep : G.alphaLE H 3
  dis : Disjoint H D
  free : G.free (H ∪ D) 5
  hit : G.hits (H ∪ D) 8
  center : ∃ v ∉ H ∪ D, G.nbr (H ∪ D) v = H ∧ Bad G (insert v (H ∪ D)) ∧ SeesTwo G (insert v (H ∪ D))
  two : ∀ U ⊆ D, U.card = 4 → ¬G.indep U ∧ ∀ i j, ¬Lone G U i j

theorem small_high (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (c : (G.nbr s v).card = 14) (no : G.alphaLE (G.nbr s v) 3)
    (u : D ⊆ G.miss s v) : SmallHigh G (G.nbr s v) D := by
  have p := union_subset (G.nbr_subset s v) (Subset.trans u (G.miss_subset ..))
  refine ⟨c,(b.slice m (Subset.refl _)).1,no,(partition G m).2.1.mono_right u,
    free_sub p b.free,hits_sub p b.hits,⟨v,?_,?_,b.sub (insert_subset m p),a.sub (insert_subset m p)⟩,
    fun _ t => two_edges a m (Subset.trans t u)⟩
  · intro j
    rcases mem_union.mp j with h|h
    · exact G.loop v (mem_filter.mp h).2
    exact (mem_filter.mp (u h)).2.1 rfl
  ext i
  exact ⟨fun j => mem_filter.mpr ⟨p (mem_filter.mp j).1,(mem_filter.mp j).2⟩,
    fun j => mem_filter.mpr ⟨mem_union_left _ j,(mem_filter.mp j).2⟩⟩

/-- Every call to valid includes the center, even for a partial placement. -/
theorem SmallHigh.centered (h : SmallHigh G H D) :
    ∃ v ∉ H ∪ D, ∀ P ⊆ D, G.nbr (H ∪ P) v = H ∧ Bad G (insert v (H ∪ P)) := by
  obtain ⟨w,o,e,b,_⟩ := h.center
  refine ⟨w,o,fun P p => ⟨?_,b.sub (insert_subset_insert w (union_subset_union (Subset.refl H) p))⟩⟩
  ext i
  constructor
  · intro j
    rw [← e]
    exact mem_filter.mpr ⟨(union_subset_union (Subset.refl H) p) (mem_filter.mp j).1,(mem_filter.mp j).2⟩
  intro j
  have t : i ∈ G.nbr (H ∪ D) w := e.symm ▸ j
  exact mem_filter.mpr ⟨mem_union_left _ j,(mem_filter.mp t).2⟩

theorem extra_three (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (p : C ⊆ G.miss s v) (k : C.card = 4) (n : (G.miss s v).card = 10) :
    ∃ D ⊆ G.miss s v, C ⊆ D ∧ D.card = 7 ∧
      ∃ x ∈ D \ C, 2 ≤ (G.nbr C x).card ∧
        ∃ y ∈ (D \ C).erase x, 1 ≤ (G.nbr C y).card := by
  obtain ⟨x,h,l,y,j,q⟩ := strong_weak b a m p k n
  obtain ⟨dx,r⟩ := mem_erase.mp j
  obtain ⟨hx,ox⟩ := mem_sdiff.mp h
  obtain ⟨hy,oy⟩ := mem_sdiff.mp r
  have u := insert_subset hy (insert_subset hx p)
  have sz : (insert y (insert x C)).card = 6 := by
    rw [card_insert_of_notMem (by simp [dx,oy]),card_insert_of_notMem ox,k]
  obtain ⟨z,t⟩ := card_pos.mp (show 0 < (G.miss s v \ insert y (insert x C)).card by
    rw [card_sdiff_of_subset u,n,sz]; decide)
  obtain ⟨hz,oz⟩ := mem_sdiff.mp t
  exact ⟨_,insert_subset hz u,by intro i e; simp [e],by rw [card_insert_of_notMem oz,sz],
    x,by simp [ox],l,y,by simp [dx,oy],by omega⟩

def NoHighSeven := ∀ (G : Graph) (H D : Vertices), SmallHigh G H D → D.card = 7 →
  ∀ C ⊆ D, C.card = 4 → G.clique C →
  ∀ x ∈ D \ C, 2 ≤ (G.nbr C x).card → ∀ y ∈ (D \ C).erase x, 1 ≤ (G.nbr C y).card → False

def NoHighSix := ∀ (G : Graph) (H A J : Vertices), SmallHigh G H (A ∪ J) →
  Disjoint A J → A.card = 3 → G.clique A → J.card = 3 → G.indep J →
  (∀ y ∈ J, (A \ G.nbr A y).card = 1) →
  (∀ x ∈ A, (J \ G.nbr J x).card = 1) →
  (∀ x ∈ A, G.alphaLE (H \ G.nbr H x) 2) → False

theorem high_in_four (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25) (cap : Cap G s 14)
    (seven : NoHighSeven) (six : NoHighSix) (m : v ∈ s) (I : Vertices)
    (h : Four G s I) (j : v ∈ I) : (G.nbr s v).card ≤ 13 := by
  by_contra! l
  have c : (G.nbr s v).card = 14 := le_antisymm (cap _ m) l
  have na := (center_four m).mp ⟨I,h,j⟩
  obtain ⟨J,u,k,i⟩ := not_not.mp (mt alpha_iff.mpr na)
  have no := b.no_four_neighbors m u k i
  have f : G.free (G.miss s v) 4 := by
    apply free_iff.mpr
    rintro ⟨C,p,t,g⟩
    obtain ⟨D,r,w,sz,x,e,dx,y,o,dy⟩ := extra_three b a m p t (high_size m n c)
    exact seven G _ D (small_high b a m c no r) sz C w t g x e dx y o dy
  obtain ⟨A,p,t,g⟩ := triangle_clique (b.remaining_triangle m n c u k)
  obtain ⟨q,r⟩ := match_missing a m u k i p t g f
  exact six G _ A J (small_high b a m c no (union_subset (Subset.trans p sdiff_subset) u))
    (disjoint_of_subset_left p sdiff_disjoint) t g k i q r
    (fun _ e => b.outside_mask m u k i (mem_sdiff.mp (p e)).1 (mem_sdiff.mp (p e)).2)

end A404254Lean.Term25
