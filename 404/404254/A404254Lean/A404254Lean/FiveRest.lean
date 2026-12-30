import A404254Lean.ThirdVertex

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

theorem earlier_iff (hx : x ∉ s) (hy : y ∉ s) (hz : z ∈ G.pool s x y) (m : z ∈ M) :
    G.earlierTest s M x y z ↔ ∃ w ⊆ s, w.card = 5 ∧ z ∈ w ∧
      (∀ i ∈ w, i ∈ M → z ≤ i) ∧ ¬G.tri (insert x (insert y w)) := by
  rw [earlierTest,canExtend_iff (seed_valid hx hy hz m)]
  have zn := (mem_filter.mp hz).1
  constructor
  · rintro ⟨w,b,c,d⟩
    have sub : w ⊆ G.pool s x y := fun _ hi => (mem_filter.mp (b hi)).1
    have h : insert z w ⊆ s := insert_subset zn (fun _ hi => (mem_filter.mp (sub hi)).1)
    have out : z ∉ w := fun hi => lt_irrefl z ((mem_filter.mp (b hi)).2.1 m)
    refine ⟨insert z w,h,by rw [card_insert_of_notMem out,c],mem_insert_self ..,?_,
      (unlinked_thin hx hy h).mpr ⟨insert_subset hz sub,?_⟩⟩
    · intro i hi mi
      rcases mem_insert.mp hi with rfl|iw
      · exact le_rfl
      · exact ((mem_filter.mp (b iw)).2.1 mi).le
    · rw [union_comm,insert_union,insert_union,singleton_union] at d
      exact d
  · rintro ⟨w,b,c,q,l,d⟩
    obtain ⟨sub,t⟩ := (unlinked_thin hx hy b).mp d
    refine ⟨w.erase z,?_,by rw [card_erase_of_mem q,c],?_⟩
    · intro i hi
      obtain ⟨e,r⟩ := mem_erase.mp hi
      refine mem_filter.mpr ⟨sub r,fun j => lt_of_le_of_ne (l i r j) e.symm,
        (thin_four hz (sub r)).mp ?_⟩
      exact fun a => d (tri_mono (insert_subset_insert x (insert_subset_insert y
        (insert_subset q (singleton_subset_iff.mpr r)))) a)
    · rw [union_comm,insert_union,insert_union,singleton_union,insert_erase q]
      exact t

theorem earliest_or_base (hx : x ∉ s) (hy : y ∉ s) :
    (∀ w ⊆ s, w.card = 5 → G.tri (insert x (insert y w))) ↔
    (∀ w ⊆ s \ M, w.card = 5 → G.tri (insert x (insert y w))) ∧
    ∀ z ∈ G.pool s x y ∩ M, ¬G.earlierTest s M x y z := by
  constructor
  · intro h
    refine ⟨fun w b => h w (Subset.trans b sdiff_subset),?_⟩
    intro z hz e
    obtain ⟨p,m⟩ := mem_inter.mp hz
    obtain ⟨w,b,c,_,_,d⟩ := (earlier_iff hx hy p m).mp e
    exact d (h w b c)
  · rintro ⟨a,h⟩ w b c
    by_contra d
    by_cases u : (w ∩ M).Nonempty
    · obtain ⟨z,m,l⟩ := exists_min_image (w ∩ M) id u
      obtain ⟨r,q⟩ := mem_inter.mp m
      have p := ((unlinked_thin hx hy b).mp d).1 r
      exact h z (mem_inter.mpr ⟨p,q⟩) ((earlier_iff hx hy p q).mpr
        ⟨w,b,c,r,fun i hi mi => l i (mem_inter.mpr ⟨hi,mi⟩),d⟩)
    · exact d (a w (fun i hi => mem_sdiff.mpr
        ⟨b hi,fun mi => u ⟨i,mem_inter.mpr ⟨hi,mi⟩⟩⟩) c)

end A404254Lean.Graph
