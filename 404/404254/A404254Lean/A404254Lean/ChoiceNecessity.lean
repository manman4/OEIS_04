import A404254Lean.DegreeBudget

/-! Each actual non-neighbour of a maximum-degree centre passes every
individual test. This direction is used when ruling out completions. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s : Vertices} {v x : ℕ}

theorem necessary_choices (c : s.card = 18) (f : G.free s 5) (p : G.hits s 7)
    (hv : v ∈ s) (m : G.degreeLE s (G.nbr s v).card) (hx : x ∈ G.miss s v) :
    let H := G.nbr s v
    let X := G.nbr H x
    (∀ i ∈ H, (G.nbr (insert v H) i).card = H.card → i ∉ X) ∧
    ¬G.compl.tri (H \ X) ∧ X.card + (17 - H.card - 5) ≤ H.card ∧
    (∀ u ⊆ H, u.card = 6 → ¬G.tri u → G.hasEdge (u ∩ X)) := by
  obtain ⟨alpha,_,a⟩ := root_conditions c.ge f p hv
  obtain ⟨mx,n,e⟩ := mem_filter.mp hx
  have out : x ∉ G.nbr s v := fun b => e (mem_filter.mp b).2
  have off : x ∉ insert v (G.nbr s v) := fun b => out ((mem_insert.mp b).resolve_left n)
  have sub := insert_subset mx (G.nbr_subset s v)
  have h := (one_new a out rfl).mp ⟨free_sub sub f,alpha_sub sub alpha,hits_sub sub p⟩
  have d := limited_degree alpha f hv hx m
  have eq : (G.miss s v).card = 17 - (G.nbr s v).card := by
    have := G.card_nbr_add_miss hv
    omega
  rw [eq] at d
  refine ⟨?_,h.1,d,h.2⟩
  intro i hi full k
  exact saturated m (insert_subset hv (G.nbr_subset s v)) mx off
    (mem_insert_of_mem hi) full (mem_filter.mp k).2

end A404254Lean.Graph
