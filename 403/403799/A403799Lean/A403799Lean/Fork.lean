import A403799Lean.ThirdTable

/-! The two possible crossings at an intersecting pair of triples. -/
namespace A403799
open Finset
open scoped Classical
variable {P D : Blocks 15} {t : Lookup15} {v w z a b c d : Pt15}

structure Fork (P D : Blocks 15) (z a b c d : Pt15) : Prop where
  pair : D = {{z,a,b},{z,c,d}}
  left : ({z,a,b} : Finset Pt15) ∈ P
  right : ({z,c,d} : Finset Pt15) ∈ P
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d

lemma fork_swap (f : Fork P D z a b c d) : Fork P D z a b d c := by
  have e : ({z,d,c} : Finset Pt15) = {z,c,d} := by rw [pair_comm d c]
  exact ⟨by rw [e,f.pair],f.left,by rw [e]; exact f.right,f.ad,f.ac,f.bd,f.bc⟩

lemma fork_exists (h : ThirdTable P t) (m : D ∈ P.powersetCard 2)
    (meet : ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ z ∈ A ∧ z ∈ B) :
    ∃ a b c d, Fork P D z a b c d := by
  obtain ⟨A,ha,B,hb,ne,x,y⟩ := meet
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp m
  have eq : D = {A,B} := (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    (by rw [sz,card_pair ne])).symm
  have get (S : Finset Pt15) (s : S ∈ D) (u : z ∈ S) : ∃ i j, S = {z,i,j} := by
    obtain ⟨i,j,_,e⟩ := card_eq_two.mp (show (S.erase z).card = 2 by
      rw [card_erase_of_mem u,h.size S (sub s)])
    exact ⟨i,j,by rw [← e,insert_erase u]⟩
  obtain ⟨a,b,rfl⟩ := get A ha x
  obtain ⟨c,d,rfl⟩ := get B hb y
  have l := sub ha
  have r := sub hb
  have diff {i j k l : Pt15} (s : ({z,i,j} : Finset Pt15) ∈ P)
      (u : ({z,k,l} : Finset Pt15) ∈ P)
      (e : ({z,i,j} : Finset Pt15) ≠ {z,k,l}) : i ≠ k := by
    rintro rfl
    have g := h.lookup z i (triple_ne (h.size _ s)).1
    have q := ((g j).mp s).symm.trans ((g l).mp u)
    exact e (by rw [q])
  have l' : ({z,b,a} : Finset Pt15) ∈ P := by rw [pair_comm b a]; exact l
  have r' : ({z,d,c} : Finset Pt15) ∈ P := by rw [pair_comm d c]; exact r
  exact ⟨a,b,c,d,eq,l,r,diff l r ne,diff l r' (by rw [pair_comm d c]; exact ne),
    diff l' r (by rw [pair_comm b a]; exact ne),
    diff l' r' (by rw [pair_comm b a,pair_comm d c]; exact ne)⟩

lemma event_data (h : ThirdTable P t) (m : Increment P v (D,w)) :
    D ∈ P.powersetCard 2 ∧ (∃ z, ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ z ∈ A ∧ z ∈ B) ∧
    v ∈ insert w (D.biUnion id) := by
  obtain ⟨z,a,b,c,d,e,l,r,_,_,sz,mem⟩ := m
  change D = _ at e
  rw [e]
  change ({z,a,b,c,d,w} : Finset Pt15).card = 6 at sz
  have ne : ({z,a,b} : Finset Pt15) ≠ {z,c,d} := by
    intro eq
    have sub : ({z,a,b,c,d,w} : Finset Pt15) ⊆ insert w {z,c,d} := by
      have la : a ∈ ({z,c,d} : Finset Pt15) := by rw [← eq]; simp
      have lb : b ∈ ({z,c,d} : Finset Pt15) := by rw [← eq]; simp
      intro i hi
      simp only [mem_insert,mem_singleton] at hi la lb ⊢
      clear * - hi la lb
      grind
    have le := (card_le_card sub).trans (card_insert_le _ _)
    rw [h.size _ r,sz] at le
    omega
  refine ⟨mem_powersetCard.mpr ⟨insert_subset l (singleton_subset_iff.mpr r),card_pair ne⟩,
    ⟨z,_,by exact mem_insert_self _ _,_,by exact mem_insert_of_mem (mem_singleton_self _),
      ne,by simp,by simp⟩,?_⟩
  change v ∈ ({z,a,b,c,d,w} : Finset Pt15) at mem
  simp only [mem_biUnion,mem_insert,mem_singleton,id_eq,exists_eq_left,or_and_right,exists_or] at mem ⊢
  clear * - mem
  tauto

/-- The event determines a partner across the two blocks, regardless
of which block was listed first in the existential definition. -/
lemma partner (h : ThirdTable P t) (m : Increment P v (D,w))
    {A B : Finset Pt15} (eq : D = {A,B}) {x} (xa : x ∈ A) (xb : x ∉ B) :
    ∃ y ∈ B, y ∉ A ∧ t x y = w := by
  obtain ⟨s,i,j,k,l,e,L,R,g,f,sz,_⟩ := m
  change D = _ at e
  change ({s,i,j,k,l,w} : Finset Pt15).card = 6 at sz
  have ik := (triple_ne (h.size _ g)).1
  have jl := (triple_ne (h.size _ f)).1
  have u : t i k = w := (h.lookup i k ik _).mp g
  have y : t j l = w := (h.lookup j l jl _).mp f
  have u' := (lookup_swap h ik.symm).trans u
  have y' := (lookup_swap h jl.symm).trans y
  have a0 := triple_ne (h.size _ L)
  have b0 := triple_ne (h.size _ R)
  have cross : i ≠ l ∧ j ≠ k := by
    have cut : ({i,j,k,l,w} : Finset Pt15).card ≥ 5 := by
      have := card_insert_le s ({i,j,k,l,w} : Finset Pt15)
      omega
    have le := card_insert_le l ({w} : Finset Pt15)
    rw [card_singleton] at le
    have le' := (card_insert_le k ({l,w} : Finset Pt15)).trans (Nat.add_le_add_right le 1)
    have le'' := (card_insert_le j ({k,l,w} : Finset Pt15)).trans (Nat.add_le_add_right le' 1)
    constructor
    · intro e
      rw [insert_eq_of_mem (by simp [e] : i ∈ ({j,k,l,w} : Finset Pt15))] at cut
      omega
    · intro e
      rw [insert_eq_of_mem (by simp [e] : j ∈ ({k,l,w} : Finset Pt15))] at cut
      have := card_insert_le i ({k,l,w} : Finset Pt15)
      omega
  have ea : A = {s,i,j} ∨ A = {s,k,l} := by
    have q : A ∈ D := by rw [eq]; simp
    rwa [e,mem_insert,mem_singleton] at q
  have eb : B = {s,i,j} ∨ B = {s,k,l} := by
    have q : B ∈ D := by rw [eq]; simp
    rwa [e,mem_insert,mem_singleton] at q
  clear * - ea eb xa xb a0 b0 ik jl cross u y u' y'
  rcases ea with rfl|rfl <;> rcases eb with rfl|rfl <;> simp only [mem_insert,mem_singleton] at xa xb ⊢
  · contradiction
  · rcases xa with rfl|rfl|rfl
    · exact (xb (.inl rfl)).elim
    · exact ⟨k,by simp,by grind,u⟩
    · exact ⟨l,by simp,by grind,y⟩
  · rcases xa with rfl|rfl|rfl
    · exact (xb (.inl rfl)).elim
    · exact ⟨i,by simp,by grind,u'⟩
    · exact ⟨j,by simp,by grind,y'⟩
  · contradiction

end A403799
