import A404254Lean.Roots

/-! Invariance of the padded, sorted degree labels. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
noncomputable section
variable {G H : Graph} {s : Vertices} {f : ℕ → ℕ} {v : ℕ}

theorem Relabel.neighbours (r : Relabel G H s f) (hv : v ∈ s) :
    H.nbr (s.image f) (f v) = (G.nbr s v).image f := by
  ext j
  constructor
  · intro m
    obtain ⟨u,e⟩ := mem_filter.mp m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp u
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(r.edge _ hv _ hi).mp e⟩,rfl⟩
  · intro m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    obtain ⟨u,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_image_of_mem _ u,(r.edge _ hv _ u).mpr e⟩

theorem Relabel.degree (r : Relabel G H s f) (hv : v ∈ s) :
    (H.nbr (s.image f) (f v)).card = (G.nbr s v).card := by
  rw [r.neighbours hv,(r.sub (G.nbr_subset s v)).size]

def label (G : Graph) (s : Vertices) (v : ℕ) : ℕ :=
  (G.nbr s v).card + ∑ i ∈ G.nbr s v, 2 ^ (4 * (G.nbr s i).card)

theorem Relabel.same_label (r : Relabel G H s f) (hv : v ∈ s) :
    H.label (s.image f) (f v) = G.label s v := by
  unfold label
  rw [r.degree hv,r.neighbours hv,sum_image (r.sub (G.nbr_subset s v)).inj]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro i hi
  rw [r.degree (G.nbr_subset s v hi)]

theorem label_ranges (n : s.card ≤ 13) (hv : v ∈ s) (G : Graph) :
    (G.nbr s v).card < 16 ∧
    (∀ d, ((G.nbr s v).filter fun i => (G.nbr s i).card = d).card < 16) ∧
    (∀ i ∈ G.nbr s v, 1 ≤ (G.nbr s i).card ∧ 4 * (G.nbr s i).card + 3 < 64) := by
  have := G.card_nbr_add_miss hv
  refine ⟨by omega,fun d => (card_filter_le _ _).trans_lt (by omega),?_⟩
  intro i hi
  have := G.card_nbr_add_miss (G.nbr_subset s v hi)
  exact ⟨card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,G.symm (mem_filter.mp hi).2⟩⟩,by omega⟩

def sortedKey (G : Graph) (s : Vertices) (L : List ℕ) : Prop :=
  L.Pairwise (· ≤ ·) ∧ ∀ d, L.count d =
    (s.filter fun i => G.label s i = d).card + (if d = 0 then 13 - s.card else 0)

theorem Relabel.same_key (r : Relabel G H s f) {L M : List ℕ}
    (l : G.sortedKey s L) (m : H.sortedKey (s.image f) M) : L = M := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) l.1 m.1
  apply List.perm_iff_count.mpr
  intro d
  have e : ((s.image f).filter fun i => H.label (s.image f) i = d) =
      (s.filter fun i => G.label s i = d).image f := by
    ext j
    constructor
    · intro h
      obtain ⟨a,b⟩ := mem_filter.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp a
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(r.same_label hi).symm.trans b⟩,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨a,b⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_image_of_mem _ a,(r.same_label a).trans b⟩
  rw [l.2 d,m.2 d,e,(r.sub (filter_subset _ s)).size,r.size]

end
end A404254Lean.Graph
