import A404254Lean.Keys
import A404254Lean.OptionOrder

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

variable {J : Graph} {f g : ℕ → ℕ}

theorem fit_sub (m : G.fit s d) (h : u ⊆ s) : G.fit u d :=
  ⟨legal_sub h m.1,fun i hi =>
    (card_le_card (filter_subset_filter (G.adj i) h)).trans (m.2 i (h hi))⟩

theorem Relabel.fit_image (r : Relabel G J s f) (a : G.fit s d) :
    J.fit (s.image f) d := by
  refine ⟨⟨r.forbidden.mpr a.1.1,?_,r.all_hit.mpr a.1.2.2⟩,?_⟩
  · intro w hw h
    obtain ⟨t,b,rfl⟩ := lift_subset hw
    rw [(r.sub b).size]
    exact a.1.2.1 t b ((r.sub b).independent.mp h)
  · intro j hj
    obtain ⟨i,m,rfl⟩ := mem_image.mp hj
    rw [r.degree m]
    exact a.2 i m

theorem Relabel.transfer_weight (r : Relabel G J s f) (sub : H ⊆ s) (i : ℕ) :
    weight (H.image f) ((G.nbr s i).image f) = (G.nbr H i).card := by
  have e : (G.nbr s i).image f ∩ H.image f = (G.nbr H i).image f := by
    ext j
    constructor
    · intro h
      obtain ⟨a,b⟩ := mem_inter.mp h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp b
      obtain ⟨q,hq,eq⟩ := mem_image.mp a
      obtain ⟨u,z⟩ := mem_filter.mp hq
      have w := r.inj u (sub hp) eq
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,w ▸ z⟩,rfl⟩
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨u,z⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨sub u,z⟩),mem_image_of_mem _ u⟩
  unfold weight
  rw [e,(r.sub (Subset.trans (G.nbr_subset _ _) sub)).size]

theorem Relabel.transfer_supply (r : Relabel G J s f) (sub : H ⊆ s) (d : ℕ) :
    J.supply (s.image f) (H.image f) d = G.supply s H d := by
  unfold supply
  rw [sum_image (r.sub sub).inj]
  exact sum_congr rfl fun i m => by rw [r.degree (sub m)]

theorem image_next (eq : ∀ i ∈ s, g i = f i) (e : g x = z) (G : Graph) (y : ℕ) :
    (G.nbr (insert x s) y).image g =
      if G.adj x y then insert z ((G.nbr s y).image f) else (G.nbr s y).image f := by
  have h : (G.nbr s y).image g = (G.nbr s y).image f :=
    image_congr (fun i hi => eq i (G.nbr_subset s y hi))
  rw [next_type]
  split <;> simp only [image_insert,e,h]

theorem fit_transfer (r : Relabel G J s f) (hx : x ∉ s) (hz : z ∉ s.image f)
    (a : G.fit (insert x s) d) :
    (J.attach z ((G.nbr s x).image f)).fit (insert z (s.image f)) d := by
  obtain ⟨g,_,_,q,b⟩ := extend_relabel r hx hz
  rw [← b]
  exact q.fit_image a

end A404254Lean.Graph
