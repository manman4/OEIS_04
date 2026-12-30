import A404254Lean.Basic

/-! Relabeling an induced subgraph via any injection on vertex labels. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical

variable {G H : Graph} {f : ℕ → ℕ} {s u : Vertices} {k : ℕ}

structure Relabel (G H : Graph) (s : Vertices) (f : ℕ → ℕ) : Prop where
  inj : Set.InjOn f ↑s
  edge : ∀ i ∈ s, ∀ j ∈ s, H.adj (f i) (f j) ↔ G.adj i j

namespace Relabel
theorem sub (r : Relabel G H s f) (h : u ⊆ s) : Relabel G H u f :=
  ⟨fun _ hi _ hj e => r.inj (h hi) (h hj) e, fun i hi j hj => r.edge i (h hi) j (h hj)⟩

theorem size (r : Relabel G H s f) : (s.image f).card = s.card :=
  card_image_iff.mpr r.inj

theorem cliques (r : Relabel G H s f) : H.clique (s.image f) ↔ G.clique s := by
  constructor
  · intro c i hi j hj n
    exact (r.edge i hi j hj).mp (c (mem_image_of_mem f hi) (mem_image_of_mem f hj)
      (fun e => n (r.inj hi hj e)))
  · intro c i hi j hj n
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact (r.edge a ha b hb).mpr (c ha hb (fun e => n (congrArg f e)))

theorem independent (r : Relabel G H s f) : H.indep (s.image f) ↔ G.indep s := by
  constructor
  · intro c i hi j hj e
    exact c (mem_image_of_mem f hi) (mem_image_of_mem f hj) ((r.edge i hi j hj).mpr e)
  · intro c i hi j hj e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact c ha hb ((r.edge a ha b hb).mp e)

theorem triangles (r : Relabel G H s f) : H.tri (s.image f) ↔ G.tri s := by
  constructor
  · rintro ⟨i,hi,j,hj,k',hk,x,y,z⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hk
    exact ⟨a,ha,b,hb,c,hc,(r.edge _ ha _ hb).mp x,(r.edge _ ha _ hc).mp y,
      (r.edge _ hb _ hc).mp z⟩
  · rintro ⟨a,ha,b,hb,c,hc,x,y,z⟩
    exact ⟨_,mem_image_of_mem f ha,_,mem_image_of_mem f hb,_,mem_image_of_mem f hc,
      (r.edge _ ha _ hb).mpr x,(r.edge _ ha _ hc).mpr y,(r.edge _ hb _ hc).mpr z⟩

theorem lift_subset (h : u ⊆ s.image f) : ∃ t ⊆ s, t.image f = u := by
  refine ⟨s.filter (fun i => f i ∈ u),filter_subset ..,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp ha).2
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (h hx)
    exact mem_image_of_mem f (mem_filter.mpr ⟨ha,hx⟩)

theorem forbidden (r : Relabel G H s f) : H.free (s.image f) k ↔ G.free s k := by
  constructor
  · intro a t ht c
    rw [← (r.sub ht).size]
    exact a _ (image_mono f ht) ((r.sub ht).cliques.mpr c)
  · intro a t ht c
    obtain ⟨w,hw,rfl⟩ := lift_subset ht
    rw [(r.sub hw).size]
    exact a _ hw ((r.sub hw).cliques.mp c)

theorem same_b (r : Relabel G H s f) : H.b (s.image f) = G.b s := by
  apply le_antisymm
  · apply b_le_iff.mpr
    intro t ht c
    obtain ⟨w,hw,rfl⟩ := lift_subset ht
    rw [(r.sub hw).size]
    exact card_le_b hw (mt (r.sub hw).triangles.mpr c)
  · apply b_le_iff.mpr
    intro t ht c
    rw [← (r.sub ht).size]
    exact card_le_b (image_mono f ht) (mt (r.sub ht).triangles.mp c)

theorem all_hit (r : Relabel G H s f) : H.hits (s.image f) k ↔ G.hits s k := by
  rw [hits_iff,hits_iff,r.same_b]

end Relabel
end A404254Lean.Graph
