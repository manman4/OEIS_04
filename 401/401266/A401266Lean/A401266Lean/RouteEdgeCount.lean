import A401266Lean.RouteReplay

/-! The only missing pair outside X is the pair of anchors. Count the usable edges before assigning mask bits. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace SevenRoutes
variable {R : Points} {E : Family} {k : ℕ}
variable {M N G : Family} {e : ℕ → ℕ}
open RowSearch

theorem anchor_gap (s : Sides V H a b c d X Y) (h : System V H)
    (hv : V.card = 23) (hc : H.card = 83) (hd : D ∈ restrict H Y) :
    let T := coreSet a b X D
    ((unused (restrict H T) T).filter fun p => ¬ (p ∩ X).Nonempty) = {{a,b}} := by
  let T := coreSet a b X D
  have sd : D ⊆ T := subset_union_right
  have sb : base a b X ⊆ T := subset_union_left
  have blocked {i j : ℕ} (di : i ∈ D) (tj : j ∈ T) (nj : j ∉ X) :
      ∃ t ∈ restrict H T, ({i,j} : Points) ⊆ t := by
    rcases mem_union.mp tj with bj|dj
    · obtain ⟨_,_,_,l,_,r,_,_,_,_,eq⟩ := s.route_choice h hv hc ((mem_restrict.mp hd).2 di)
      have useEdge {w : ℕ} (m : ({j,w} : Points) ∈ row H (base a b X) i) :
          ∃ t ∈ restrict H T, ({i,j} : Points) ⊆ t := by
        obtain ⟨sub,_,ht⟩ := mem_row.mp m
        exact ⟨_,mem_restrict.mpr ⟨ht,insert_subset (sd di) (sub.trans sb)⟩,
          insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (by simp))⟩
      simp only [base,mem_insert] at bj
      rcases bj with rfl|rfl|m
      · apply useEdge (w := l); rw [eq]; simp
      · apply useEdge (w := r); rw [eq]; simp
      · exact (nj m).elim
    · exact ⟨D,mem_restrict.mpr ⟨(mem_restrict.mp hd).1,sd⟩,
        insert_subset di (singleton_subset_iff.mpr dj)⟩
  ext p
  rw [mem_singleton]
  constructor
  · intro m
    obtain ⟨mp,no⟩ := mem_filter.mp m
    obtain ⟨tp,free⟩ := mem_filter.mp mp
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp tp
    have miss {i : ℕ} (ip : i ∈ p) : i ∉ X := fun ix => no ⟨i,mem_inter.mpr ⟨ip,ix⟩⟩
    have away {i j : ℕ} (eq : p = {i,j}) : i ∉ D := by
      intro di
      have jp : j ∈ p := by rw [eq]; simp
      obtain ⟨t,ht,st⟩ := blocked di (sub jp) (miss jp)
      exact free t ht (eq.symm ▸ st)
    have out : ∀ z ∈ p, z ∉ D := by
      obtain ⟨i,j,_,eq⟩ := card_eq_two.mp sz
      intro z hz
      rw [eq] at hz
      rcases mem_insert.mp hz with rfl|m
      · exact away eq
      · exact mem_singleton.mp m ▸ away (eq.trans (pair_comm i j))
    apply eq_of_subset_of_card_le _ (by rw [sz,card_eq_two.mpr ⟨_,_,s.ne,rfl⟩])
    intro z hz
    have bz := (mem_union.mp (sub hz)).resolve_right (out z hz)
    simpa [base,miss hz] using bz
  · rintro rfl
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨?_,card_eq_two.mpr ⟨_,_,s.ne,rfl⟩⟩,fun t ht => (mem_filter.mp s.edge).2 t
        (mem_restrict.mp ht).1⟩,?_⟩
    · apply Subset.trans _ sb; simp [base]
    · rintro ⟨z,hz⟩
      obtain ⟨zp,zx⟩ := mem_inter.mp hz
      exact (mem_sdiff.mp (s.left_sub zx)).2 zp

theorem usable_card (s : Sides V H a b c d X Y) (h : System V H)
    (hv : V.card = 23) (hc : H.card = 83) (hd : D ∈ restrict H Y)
    (nt : (coreSet a b X D).card = 16) (ng : (restrict H (coreSet a b X D)).card = 18 + k) :
    let T := coreSet a b X D
    (usable T X (restrict H T)).card = 65 - 3*k := by
  have cnt := (h.restrictTo (coreSet a b X D)).pair_count
  rw [nt,ng,show Nat.choose 16 2 = 120 from by decide] at cnt
  have bal := card_filter_add_card_filter_not
    (s := unused (restrict H (coreSet a b X D)) (coreSet a b X D)) (fun p => (p ∩ X).Nonempty)
  rw [anchor_gap s h hv hc hd,card_singleton] at bal
  dsimp only [usable]
  omega

end SevenRoutes

end A401266Lean
