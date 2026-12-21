import A401266Lean.LinkShape

/-! Covering one link using two specified points and one point of the other group. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def LinkCovered (R : Family) (B : Points) (a b : ℕ) : Prop :=
  ∃ c ∈ B, Covers R {a,b,c}

namespace LinkShape
variable {A B p q r : Points} {R : Family} {o a b : ℕ} (s : LinkShape R A B o)

theorem make_cover (e : R = {p,q,r}) (ha : a ∈ p) (hb : b ∈ q)
    (hc : (r ∩ B).Nonempty) : LinkCovered R B a b := by
  obtain ⟨c,hc⟩ := hc
  refine ⟨c,(mem_inter.mp hc).2,?_⟩
  rw [e]
  intro t ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨a,ha,by simp⟩
  · exact ⟨b,hb,by simp⟩
  · exact ⟨c,(mem_inter.mp hc).1,by simp⟩

include s

theorem choose_two : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ LinkCovered R B a b := by
  obtain ⟨p,q,r,pq,pr,_,e,np,nq⟩ := s.two_good
  have hp : p ∈ R := by rw [e]; simp
  have hq : q ∈ R := by rw [e]; simp
  have hr : r ∈ R := by rw [e]; simp
  obtain ⟨a,ha⟩ := (s.ab _ hp np).1
  obtain ⟨ap,aa⟩ := mem_inter.mp ha
  rcases s.either _ hr with ar|br
  · obtain ⟨b,hb⟩ := ar
    obtain ⟨br,ba⟩ := mem_inter.mp hb
    refine ⟨a,aa,b,ba,fun eq => s.avoid hr hp pr br (eq ▸ ap),
      make_cover (p:=p) (q:=r) (r:=q) ?_ ap br (s.ab _ hq nq).2⟩
    rw [e]
    ext z
    simp only [mem_insert,mem_singleton]
    tauto
  · obtain ⟨b,hb⟩ := (s.ab _ hq nq).1
    obtain ⟨bq,ba⟩ := mem_inter.mp hb
    exact ⟨a,aa,b,ba,fun eq => s.avoid hq hp pq bq (eq ▸ ap),make_cover e ap bq br⟩

theorem all_used (hn : o ∉ R.biUnion id) : A ⊆ R.biUnion id := by
  let F := fun p : Points => p ∩ A
  have hd : (R : Set Points).PairwiseDisjoint F := by
    intro p hp q hq ne
    exact disjoint_left.mpr fun _ hz hw => disjoint_left.mp (s.sep hp hq ne)
      (mem_inter.mp hz).1 (mem_inter.mp hw).1
  have sub : R.biUnion F ⊆ A := by
    intro z hz
    obtain ⟨p,_,hm⟩ := mem_biUnion.mp hz
    exact (mem_inter.mp hm).2
  have eq : R.biUnion F = A := by
    apply eq_of_subset_of_card_le sub
    rw [card_biUnion hd,s.three,← s.size]
    calc
      R.card = ∑ _p ∈ R, 1 := by simp
      _ ≤ ∑ p ∈ R, (F p).card := by
        apply sum_le_sum
        intro p hp
        exact card_pos.mpr (s.ab _ hp (fun h => hn (mem_biUnion.mpr ⟨p,hp,h⟩))).1
  intro z hz
  rw [← eq] at hz
  obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hz
  exact mem_biUnion.mpr ⟨p,hp,(mem_inter.mp hm).1⟩

theorem any_two (hn : o ∉ R.biUnion id) (ha : a ∈ A) (hb : b ∈ A) (ne : a ≠ b) :
    LinkCovered R B a b := by
  obtain ⟨p,hp,ap⟩ := mem_biUnion.mp (s.all_used hn ha)
  obtain ⟨q,hq,bq⟩ := mem_biUnion.mp (s.all_used hn hb)
  have pq : p ≠ q := by
    rintro rfl
    have e : ({a,b} : Points) = p :=
      eq_of_subset_of_card_le (insert_subset ap (singleton_subset_iff.mpr bq))
        (by rw [s.pair _ hp,card_eq_two.mpr ⟨_,_,ne,rfl⟩])
    apply s.narrow p hp
    rw [← e]
    exact insert_subset ha (singleton_subset_iff.mpr hb)
  have he : ((R.erase p).erase q).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨pq.symm,hq⟩),card_erase_of_mem hp,s.size]
  obtain ⟨r,er⟩ := card_eq_one.mp he
  have hr : r ∈ R := (mem_erase.mp (mem_erase.mp (show r ∈ (R.erase p).erase q by
    rw [er]; simp)).2).2
  have e : R = {p,q,r} := by
    have eq := insert_erase (mem_erase.mpr ⟨pq.symm,hq⟩)
    rw [er] at eq
    rw [← insert_erase hp,← eq]
  exact make_cover e ap bq (s.ab _ hr (fun h => hn (mem_biUnion.mpr ⟨r,hr,h⟩))).2

end LinkShape

end A401266Lean
