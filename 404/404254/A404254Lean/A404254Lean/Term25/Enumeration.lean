import A404254Lean.Term25.Family
import A404254Lean.Term25.Upper
import Mathlib.Data.Finset.Powerset

/-! Set semantics of the finite tests, independent of bit width. -/
namespace A404254Lean.Term25
open Finset Graph Mask
open scoped Classical
variable {G : Graph} {s t u : Vertices} {x y n k : ℕ}

theorem mask_diff (h : y < 2^n) :
    bits n (x &&& (2^n-(y+1))) = bits n x \ bits n y := by
  rw [bit_inter,bit_compl h]
  ext i
  simp only [mem_inter,mem_sdiff,bit_mem,mem_range]
  tauto

theorem mask_sub (h : x < 2^n) :
    bits n x ⊆ bits n y ↔ x &&& y = x := by
  have d : x &&& y < 2^n := lt_of_le_of_lt Nat.and_le_left h
  constructor
  · intro a
    exact bit_inj d h ((bit_inter ..).trans (inter_eq_left.mpr a))
  intro b
  exact inter_eq_left.mp ((bit_inter ..).symm.trans (congrArg (bits n) b))

theorem thin_iff :
    Thin G s ↔ ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s,
      y ≠ x → z ≠ x → ¬G.adj x y → ¬G.adj x z → y = z := by
  constructor
  · exact fun h x m y p z q d e a b =>
      card_le_one.mp (h x m) y (mem_filter.mpr ⟨p,d,a⟩) z (mem_filter.mpr ⟨q,e,b⟩)
  intro h x m
  apply card_le_one.mpr
  intro y p z q
  obtain ⟨a,b,c⟩ := mem_filter.mp p
  obtain ⟨i,j,l⟩ := mem_filter.mp q
  exact h x m y a z i b j c l

theorem removed_iff :
    G.alphaLE (s \ t) k ↔
      ∀ I ⊆ s, I.card = k+1 → G.indep I → ¬Disjoint I t := by
  rw [alpha_iff]
  constructor
  · exact fun h I i c a d => h ⟨I,subset_sdiff.mpr ⟨i,d⟩,c,a⟩
  rintro h ⟨I,i,c,a⟩
  exact h I (subset_sdiff.mp i).1 c a (subset_sdiff.mp i).2

theorem common_miss_iff (Q : ℕ → Vertices) (rows : Vertices) (hit : ℕ → Vertices → Prop) :
    ((range n).filter fun j => ∀ i ∈ rows, ¬hit i (Q j)) = ∅ ↔
      ∀ j < n, ∃ i ∈ rows, hit i (Q j) := by
  simp [eq_empty_iff_forall_notMem]

theorem word_limits (h : (n = 10 ∧ 4 ≤ k ∧ k ≤ 6) ∨ (n = 12 ∧ k = 5))
    (m : s.card = n) (F : Finset Vertices) (a : F ⊆ s.powersetCard k) :
    F.card ≤ (if n = 10 then 252 else 792) ∧
    ∀ j < F.card, j / 64 < (if n = 10 then 4 else 13) := by
  have b := card_le_card a
  rw [card_powersetCard,m] at b
  have p : n.choose k ≤ (if n = 10 then 252 else 792) := by
    rcases h with ⟨rfl,l,u⟩|⟨rfl,rfl⟩
    · have : k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl|rfl|rfl <;> decide
    decide
  exact ⟨b.trans p,fun j q => by split <;> split at p <;> omega⟩

theorem visit_bases :
    (visits n 0 0 s ↔ s = ∅) ∧
    ((∃ t ⊆ s, visits n 0 1 t) ↔ (s ∩ range n).Nonempty) ∧
    (s.card < k → ¬∃ t ⊆ s, visits n 0 k t) := by
  refine ⟨Iff.rfl,⟨?_,?_⟩,?_⟩
  · rintro ⟨t,h,v⟩
    obtain ⟨r,c,_⟩ := visits_iff.mp v
    obtain ⟨i,m⟩ := card_pos.mp (show 0 < t.card by omega)
    exact ⟨i,mem_inter.mpr ⟨h m,r m⟩⟩
  · rintro ⟨i,m⟩
    obtain ⟨a,b⟩ := mem_inter.mp m
    exact ⟨{i},singleton_subset_iff.mpr a,visits_iff.mpr
      ⟨singleton_subset_iff.mpr b,card_singleton _,fun _ _ => Nat.zero_le _⟩⟩
  rintro l ⟨t,h,v⟩
  have := (visits_iff.mp v).2.1
  have := card_le_card h
  omega

theorem common_next (p : s = u.filter (fun j => ∀ i ∈ t, G.adj i j)) :
    s ∩ G.nbr u x = u.filter (fun j => ∀ i ∈ insert x t, G.adj i j) := by
  ext j
  simp only [p,mem_inter,mem_filter,nbr,forall_mem_insert]
  tauto

theorem submasks (a : s ⊆ bits n y) :
    ∃! x, x < 2^n ∧ x &&& y = x ∧ bits n x = s := by
  obtain ⟨x,h,m⟩ := bit_realize (n:=n) (Subset.trans a (filter_subset ..))
  exact ⟨x,⟨h,(mask_sub h).mp (m.symm ▸ a),m⟩,
    fun z hz => bit_inj hz.1 h (hz.2.2.trans m.symm)⟩

end A404254Lean.Term25
