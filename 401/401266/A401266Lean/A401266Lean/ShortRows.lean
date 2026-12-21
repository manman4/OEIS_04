import A401266Lean.RowIndexSearch

/-! On seventeen points, partial covering rows can be packed using distinct indices. Targets must be nonempty for this formulation. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace RowClique
open RowSearch
variable {r : ℕ → Family} {A : Points} {n : ℕ}

theorem short_size (hv : V.card = 17) (need : (targets V H 8).Nonempty)
    {M : Family} (f : Feasible (unused H V) (targets V H 8) M) :
    M.Nonempty ∧ M.card ≤ 8 := by
  obtain ⟨T,ht⟩ := need
  obtain ⟨p,hp,_⟩ := f.2.2 T ht
  have cap := row_capacity f
  rw [hv] at cap
  exact ⟨⟨p,hp⟩,cap⟩

theorem partial_selection (hv : V.card = 17) (need : (targets V H 8).Nonempty)
    (b : Policy) (listRows : ∀ M, Emits b false (unused H V) (targets V H 8) 8 M ↔
      ∃ i ∈ A, r i = M) :
    Select r A ∅ n ↔ Pack V H 8 n := by
  rw [select_iff,pack_search_iff b,show V.card / 2 = 8 by rw [hv]]
  constructor
  · rintro ⟨S,sub,sz,cs,_⟩
    obtain ⟨g,gs,inj⟩ := enumerate_points _ sz
    exact ⟨fun i => r (g i),fun i => (listRows _).mpr ⟨g i,sub (gs i),rfl⟩,
      fun i j ne => cs _ (gs i) _ (gs j) (fun e => ne (inj e))⟩
  · rintro ⟨f,ok,sep⟩
    choose g ga eq using fun i => (listRows _).mp (ok i)
    have dif := distinct_outputs b need ok sep
    have inj : Function.Injective g := by
      intro i j e
      exact dif (by rw [← eq i,← eq j,e])
    refine ⟨univ.image g,?_,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_,
      by simp⟩
    · intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact ga x
    · intro i hi j hj ne
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      obtain ⟨y,_,rfl⟩ := mem_image.mp hj
      rw [eq x,eq y]
      exact sep x y (fun h => ne (congrArg g h))

end RowClique

end A401266Lean
