import A403799Lean.LowDegree

namespace A403799.Count
open Finset
variable {V R : Type} [DecidableEq V] [CommSemiring R]
variable (E : V → V → Prop) [DecidableRel E] (z : R)

def path : ℕ → R
  | 0 => 1
  | 1 => 1 + z
  | n+2 => path n.succ + z * path n

lemma reduced {S : Finset V} (bd : ∀ u ∈ S, (nbr E S u).card ≤ 2) (v : V) :
    ∀ u ∈ S.erase v, (nbr E (S.erase v) u).card ≤ 2 := by
  intro u hu
  exact (card_le_card (filter_subset_filter (E u) (erase_subset v S))).trans
    (bd u (mem_erase.mp hu).2)

lemma rest_eq {S : Finset V} {v} : rest E S v = S.erase v \ nbr E S v := by
  ext x; simp [rest,nbr]; tauto

theorem path_value (sym : Symmetric E) (irr : Irreflexive E)
    {S : Finset V} (con : Connected E S) (bd : ∀ u ∈ S, (nbr E S u).card ≤ 2)
    (v : V) (hv : v ∈ S) (lo : (nbr E S v).card ≤ 1) :
    poly E z S = path z S.card ∧ poly E z (S.erase v) = path z (S.card-1) := by
  induction S using Finset.strongInductionOn generalizing v with
  | _ S ih =>
    by_cases small : S.card = 1
    · obtain ⟨w,hw⟩ := card_eq_one.mp small
      subst S
      rw [mem_singleton] at hv
      subst v
      rw [complete E z irr _ (by simp),erase_singleton,empty]
      simp [path]
    have pos := card_pos.mpr (show S.Nonempty from ⟨_,hv⟩)
    have h : 2 ≤ S.card := by omega
    have ne : (S \ {v}).Nonempty := by
      rw [← card_pos,card_sdiff_of_subset (singleton_subset_iff.mpr hv),card_singleton]
      omega
    obtain ⟨w,hw,y,hy,e⟩ := con {v} (singleton_subset_iff.mpr hv) (singleton_nonempty _) ne
    rw [mem_singleton] at hw
    subst w
    have yv : y ≠ v := fun eq => irr v (eq ▸ e)
    have hit : y ∈ nbr E S v := mem_filter.mpr ⟨(mem_sdiff.mp hy).1,e⟩
    have one : nbr E S v = {y} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr hit) (by simpa using lo)).symm
    have next := connected_erase E sym irr con hv (bd _ hv) (by omega)
    have y' := mem_erase.mpr ⟨yv,(mem_sdiff.mp hy).1⟩
    obtain ⟨a,b⟩ := ih _ (erase_ssubset hv) next (reduced E bd v) y y'
      (drop_neighbor E sym bd hv hit)
    rw [card_erase_of_mem hv] at a b
    refine ⟨?_,a⟩
    rw [deletion E z sym irr hv,rest_eq,one,sdiff_singleton_eq_erase,a,b]
    have k : S.card = (S.card-2)+2 := by omega
    conv => rhs; rw [k,path]
    rw [show S.card-1 = (S.card-2).succ by omega,Nat.succ_sub_one]

theorem cycle_value (sym : Symmetric E) (irr : Irreflexive E)
    {S : Finset V} (con : Connected E S) (non : S.Nonempty)
    (reg : ∀ u ∈ S, (nbr E S u).card = 2) :
    poly E z S = path z (S.card-1) + z * path z (S.card-3) := by
  obtain ⟨v,hv⟩ := non
  have bd : ∀ u ∈ S, (nbr E S u).card ≤ 2 := fun u hu => (reg u hu).le
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (reg _ hv)
  have next := connected_erase E sym irr con hv (bd _ hv) (fun _ => reg)
  have h : ∀ w ∈ nbr E S v, w ∈ S.erase v ∧ (nbr E (S.erase v) w).card ≤ 1 := by
    intro w hw
    obtain ⟨hw',e⟩ := mem_filter.mp hw
    exact ⟨mem_erase.mpr ⟨fun t => irr v (t ▸ e),hw'⟩,drop_neighbor E sym bd hv hw⟩
  obtain ⟨ha,la⟩ := h a (by rw [eq]; simp)
  obtain ⟨hb,lb⟩ := h b (by rw [eq]; simp)
  have r := reduced E bd v
  have p := (path_value E z sym irr next r a ha la).1
  have c := connected_erase E sym irr next ha (r _ ha) (by omega)
  have low : (nbr E ((S.erase v).erase a) b).card ≤ 1 :=
    (card_le_card (filter_subset_filter (E b) (erase_subset a (S.erase v)))).trans lb
  have q := (path_value E z sym irr c (reduced E r a) b (mem_erase.mpr ⟨ne.symm,hb⟩) low).2
  have rem : rest E S v = ((S.erase v).erase a).erase b := by
    rw [rest_eq,eq]; ext; simp; tauto
  rw [card_erase_of_mem ha,card_erase_of_mem hv] at q
  rw [card_erase_of_mem hv] at p
  rw [deletion E z sym irr hv,p,rem,q]
  simp [Nat.sub_sub]

end A403799.Count
