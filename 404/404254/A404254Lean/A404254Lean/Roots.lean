import A404254Lean.Cover
import A404254Lean.Labels

/-! The three hereditary conditions for generating candidate neighbourhoods. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {s t : Vertices} {G H : Graph} {v : ℕ}

def admissible (G : Graph) (s : Vertices) : Prop :=
  G.free s 4 ∧ G.alphaLE s 3 ∧ G.hits s 7

theorem root_conditions (n : 18 ≤ s.card) (f : G.free s 5) (p : G.hits s 7) (hv : v ∈ s) :
    G.alphaLE s 3 ∧ 4 ≤ (G.nbr s v).card ∧ G.admissible (G.nbr s v) := by
  have a := alpha_three f p n
  refine ⟨a,?_,nbr_free hv f,alpha_sub (G.nbr_subset s v) a,hits_sub (G.nbr_subset s v) p⟩
  by_contra! d
  have := G.card_nbr_add_miss hv
  obtain ⟨u,hu,c,i⟩ := ramsey_fourteen (free_sub (G.miss_subset s v) f) (by omega)
  have := miss_alpha (k:=2) a hv u hu i
  omega

theorem adm_sub (a : G.admissible s) (u : t ⊆ s) : G.admissible t :=
  ⟨free_sub u a.1, alpha_sub u a.2.1, hits_sub u a.2.2⟩

theorem adm_base (G : Graph) (v : ℕ) : G.admissible {v} := by
  have small : ∀ t ⊆ ({v} : Vertices), t.card ≤ 1 := fun t h =>
    (card_le_card h).trans_eq (card_singleton v)
  exact ⟨fun t h _ => (small t h).trans_lt (by decide),
    fun t h _ => (small t h).trans (by decide),
    fun t h e => False.elim ((show t.card < 7 from (small t h).trans_lt (by decide)).ne e)⟩

theorem adm_limit (a : G.admissible s)
    (none : ∀ (J : Graph) (r : Vertices), r.card = 13 → ¬J.admissible r) : s.card ≤ 12 := by
  by_contra! e
  obtain ⟨u,hu,c⟩ := exists_subset_card_eq (s:=s) (n:=13) (by omega)
  exact none G u c (adm_sub a hu)

theorem root_range (n : s.card = 18) (f : G.free s 5) (p : G.hits s 7) (hv : v ∈ s)
    (none : ∀ (J : Graph) (r : Vertices), r.card = 13 → ¬J.admissible r) :
    4 ≤ (G.nbr s v).card ∧ (G.nbr s v).card ≤ 12 := by
  obtain ⟨_,l,a⟩ := root_conditions n.ge f p hv
  exact ⟨l, adm_limit a none⟩

theorem adm_relabel {f : ℕ → ℕ} (r : Relabel G H s f) (a : G.admissible s) :
    H.admissible (s.image f) := by
  refine ⟨r.forbidden.mpr a.1,?_,r.all_hit.mpr a.2.2⟩
  intro u hu i
  obtain ⟨t,ht,rfl⟩ := Relabel.lift_subset hu
  rw [(r.sub ht).size]
  exact a.2.1 _ ht ((r.sub ht).independent.mp i)

end A404254Lean.Graph
