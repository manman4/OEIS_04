import A403799Lean.Independence

/-! Why deleting a leaf, or deleting a point of a connected 2-regular
graph, leaves a connected path (allowing the empty graph). -/
namespace A403799.Count
open Finset
variable {V : Type} [DecidableEq V] (E : V → V → Prop) [DecidableRel E]

def nbr (S : Finset V) (v : V) := S.filter (E v)
def Connected (S : Finset V) : Prop :=
  ∀ A ⊆ S, A.Nonempty → (S \ A).Nonempty → ∃ x ∈ A, ∃ y ∈ S \ A, E x y

lemma parity (sym : Symmetric E) (irr : Irreflexive E) (S : Finset V) :
    (∑ v ∈ S, (nbr E S v).card) % 2 = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have e : ∀ v ∈ S, (nbr E (insert x S) v).card =
        (nbr E S v).card + if E x v then 1 else 0 := by
      intro v _
      by_cases h : E x v
      · simp [nbr,filter_insert,h,sym h,hx]
      · have r : ¬ E v x := fun a => h (sym a)
        simp [nbr,filter_insert,h,r]
    have a : nbr E (insert x S) x = nbr E S x := by simp [nbr,filter_insert,irr x]
    rw [sum_insert hx,a,sum_congr rfl e,sum_add_distrib,← sum_filter]
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    change ((nbr E S x).card + ((∑ v ∈ S, (nbr E S v).card) + (nbr E S x).card)) % 2 = 0
    rw [← add_assoc,add_comm (nbr E S x).card,add_assoc,← two_mul,mul_comm 2,Nat.add_mul_mod_self_right]
    exact ih

lemma cut_size (sym : Symmetric E) (irr : Irreflexive E)
    {S : Finset V} (con : Connected E S) {v} (hv : v ∈ S)
    {A : Finset V} (sub : A ⊆ S.erase v) (non : A.Nonempty)
    (closed : ∀ x ∈ A, ∀ y ∈ S.erase v, E x y → y ∈ A)
    (reg : 1 < (nbr E S v).card → ∀ x ∈ S, (nbr E S x).card = 2) :
    (nbr E S v).card ≤ 2 → (nbr E S v).card ≤ (nbr E A v).card := by
  intro ub
  have nv : v ∉ A := fun a => notMem_erase _ _ (sub a)
  have sub' := sub.trans (erase_subset _ _)
  have ends : ∀ x ∈ A, ∀ y ∈ S, E x y → y ≠ v → y ∈ A :=
    fun x hx y hy e ne => closed x hx y (mem_erase.mpr ⟨ne,hy⟩) e
  obtain ⟨x,hx,y,hy,e⟩ := con A sub' non ⟨v,mem_sdiff.mpr ⟨hv,nv⟩⟩
  have eq : y = v := Classical.byContradiction fun ne =>
    (mem_sdiff.mp hy).2 (ends x hx y (mem_sdiff.mp hy).1 e ne)
  subst y
  have pos := card_pos.mpr (show (nbr E A v).Nonempty from ⟨x,mem_filter.mpr ⟨hx,sym e⟩⟩)
  by_cases h : 1 < (nbr E S v).card
  · have deg : ∀ u ∈ A, (nbr E A u).card + (if E v u then 1 else 0) = 2 := by
      intro u hu
      have t : nbr E S u = nbr E (insert v A) u := by
        ext z
        simp only [nbr,mem_filter,mem_insert]
        exact ⟨fun ⟨hz,g⟩ => ⟨or_iff_not_imp_left.mpr (ends _ hu _ hz g),g⟩,
          fun ⟨a,g⟩ => ⟨insert_subset hv sub' (mem_insert.mpr a),g⟩⟩
      rw [← reg h u (sub' hu),t]
      by_cases a : E v u
      · simp [nbr,filter_insert,a,sym a,nv]
      · have b : ¬ E u v := fun hz => a (sym hz)
        simp [nbr,filter_insert,a,b]
    have sum := sum_congr (s₁ := A) rfl deg
    rw [sum_add_distrib,← sum_filter] at sum
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at sum
    have par := parity E sym irr A
    change (∑ x ∈ A, (nbr E A x).card) + (nbr E A v).card = A.card * 2 at sum
    omega
  · omega

lemma connected_erase (sym : Symmetric E) (irr : Irreflexive E)
    {S : Finset V} (con : Connected E S) {v} (hv : v ∈ S)
    (ub : (nbr E S v).card ≤ 2)
    (reg : 1 < (nbr E S v).card → ∀ x ∈ S, (nbr E S x).card = 2) :
    Connected E (S.erase v) := by
  intro A sub non non'
  by_contra! no
  let T := S.erase v \ A
  have left : ∀ x ∈ A, ∀ y ∈ S.erase v, E x y → y ∈ A := by
    intro x hx y hy e
    exact Classical.byContradiction fun ny => no _ hx _ (mem_sdiff.mpr ⟨hy,ny⟩) e
  have right : ∀ x ∈ T, ∀ y ∈ S.erase v, E x y → y ∈ T := by
    intro x hx y hy e
    exact mem_sdiff.mpr ⟨hy,fun a => no _ a _ hx (sym e)⟩
  have l := cut_size E sym irr con hv sub non left reg ub
  have subT : T ⊆ S.erase v := sdiff_subset
  have sub' := filter_subset_filter (E v) (sub.trans (erase_subset _ _))
  have eq := eq_of_subset_of_card_le sub' l
  obtain ⟨x,hx⟩ := non'
  have nv : v ∉ T := fun a => notMem_erase _ _ (subT a)
  obtain ⟨u,hu,y,hy,e⟩ := con T (subT.trans (erase_subset _ _)) ⟨x,hx⟩
    ⟨v,mem_sdiff.mpr ⟨hv,nv⟩⟩
  have yv : y = v := Classical.byContradiction fun ne =>
    (mem_sdiff.mp hy).2 (right _ hu _ (mem_erase.mpr ⟨ne,(mem_sdiff.mp hy).1⟩) e)
  subst y
  have g : u ∈ S.filter (E v) := mem_filter.mpr ⟨(mem_erase.mp (subT hu)).2,sym e⟩
  rw [← eq] at g
  exact (mem_sdiff.mp hu).2 (mem_filter.mp g).1

lemma drop_neighbor (sym : Symmetric E) {S : Finset V}
    (bd : ∀ x ∈ S, (nbr E S x).card ≤ 2)
    {v y} (hv : v ∈ S) (hy : y ∈ nbr E S v) : (nbr E (S.erase v) y).card ≤ 1 := by
  have eq : nbr E (S.erase v) y = (nbr E S y).erase v := by ext; simp [nbr]; tauto
  rw [eq,card_erase_of_mem (show v ∈ nbr E S y from mem_filter.mpr ⟨hv,sym (mem_filter.mp hy).2⟩)]
  have := bd y (mem_filter.mp hy).1
  omega
end A403799.Count
