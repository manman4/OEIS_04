import A404254Lean.InitialList

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

variable {J : Graph} {f : ℕ → ℕ}

theorem initial_carries (c : t.card = 18) (hv : v ∈ t)
    (a : G.fit t (G.nbr t v).card)
    (r : Relabel G J (insert v (G.nbr t v)) f) :
    G.carries (insert v (G.nbr t v)) t f
      (J.initialList ((G.nbr t v).image f) (f v)) := by
  let H := G.nbr t v
  let s := insert v H
  have e : s.image f = insert (f v) (H.image f) := image_insert f v H
  have b : s ⊆ t := insert_subset hv (G.nbr_subset _ _)
  have sub : H ⊆ s := subset_insert ..
  have eq := (r.sub sub).size
  intro y m
  obtain ⟨j,n⟩ := mem_sdiff.mp m
  have ne' : y ≠ v := fun w => n (mem_insert.mpr (.inl w))
  have no : ¬G.adj v y := fun w => n (mem_insert_of_mem (mem_filter.mpr ⟨j,w⟩))
  have ym : y ∈ G.miss t v := mem_filter.mpr ⟨j,ne',no⟩
  have deg := (necessary_choices c a.1.1 a.1.2.2 hv a.2 ym).2.2.1
  have p : G.nbr s y = G.nbr H y := center_nbr_off G _ (fun w => no (G.symm w))
  have q := fit_transfer r n (slot_free _) (fit_sub a (insert_subset j b))
  rw [e] at q
  rw [initial_mem,eq]
  refine ⟨?_,⟨?_,?_,q⟩,?_⟩
  · rw [p]
    exact image_subset_image (G.nbr_subset _ _)
  · rw [← e]
    exact image_subset_image (G.nbr_subset _ _)
  · intro h
    obtain ⟨i,u,l⟩ := mem_image.mp h
    have iv := r.inj (G.nbr_subset _ _ u) (mem_insert_self ..) l
    exact no (G.symm (iv ▸ (mem_filter.mp u).2 : G.adj y v))
  · rw [(r.sub (G.nbr_subset s y)).size,p]
    exact deg

def rootRun (J : Graph) (H : Vertices) (z : ℕ) :=
  let B := J.attach z H
  run H z H.card (17 - H.card) B (insert z H) (B.initialList H z)

theorem root_complete (c : t.card = 18) (hv : v ∈ t)
    (a : G.fit t (G.nbr t v).card)
    (r : Relabel G J (G.nbr t v) f) (hz : z ∉ (G.nbr t v).image f) :
    J.rootRun ((G.nbr t v).image f) z := by
  let H := G.nbr t v
  have out := G.nbr_excludes t v
  have eq : G.nbr H v = H := by ext; simp [H,nbr]
  obtain ⟨g,e,p,q,w⟩ := extend_relabel r out hz
  rw [eq] at q
  have he : H.image g = H.image f := image_congr e
  have b := insert_subset hv (G.nbr_subset t v)
  have d : (t \ insert v H).card = 17 - H.card := by
    rw [card_sdiff_of_subset b,c,card_insert_of_notMem out]
    unfold H
    omega
  have res := run_complete q b a (subset_insert v H) (mem_insert_self ..)
    (subset_insert v H) d (initial_carries c hv a q) (initial_order ..)
  unfold rootRun
  rw [he,p,w] at res
  simpa only [r.size] using res

end A404254Lean.Graph
