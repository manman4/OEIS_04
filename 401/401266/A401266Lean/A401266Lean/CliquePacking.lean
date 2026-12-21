import A401266Lean.RowClique
import A401266Lean.CoverPacking

/-! For a nonempty family of targets even duplicate row indices cannot inflate the packing maximum. Disjoint selected rows are automatically distinct. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace RowClique
open RowSearch
variable {r : ℕ → Family} {A : Points} {k t n : ℕ}

theorem Best.packing (b : Best r A n) (need : (targets V H k).Nonempty)
    (allRows : ∀ M, LeastMatching.Visit (unused H V) V (targets V H k) M ↔
      ∃ i ∈ A, r i = M) :
    Pack V H k t ↔ t ≤ n := by
  obtain ⟨⟨S,sub,ok,sz⟩,upper⟩ := b.sound
  constructor
  · rintro ⟨f,hf,sep⟩
    choose g ga eq using fun i => (allRows (f i)).mp (LeastMatching.visit_iff.mpr (hf i))
    obtain ⟨T,ht⟩ := need
    have inj : Function.Injective g := by
      intro i j e
      by_contra ne
      obtain ⟨p,hp,_⟩ := (hf i).2.2 T ht
      have same : f i = f j := by rw [← eq i,← eq j,e]
      exact disjoint_left.mp (sep i j ne) hp (same ▸ hp)
    have sa : univ.image g ⊆ A := by
      intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact ga x
    have cs : Compatible r (univ.image g) := by
      intro i hi j hj ne
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      obtain ⟨y,_,rfl⟩ := mem_image.mp hj
      rw [eq x,eq y]
      exact sep x y (fun h => ne (congrArg g h))
    simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using upper _ sa cs
  · intro le
    obtain ⟨T,st,ct⟩ := exists_subset_card_eq (s := S) (n := t) (by omega)
    obtain ⟨g,gt,inj⟩ := enumerate_points T ct
    exact ⟨fun i => r (g i),fun i => LeastMatching.visit_iff.mp
      ((allRows _).mpr ⟨g i,sub (st (gt i)),rfl⟩),
      fun i j ne => ok _ (st (gt i)) _ (st (gt j)) (fun e => ne (inj e))⟩

end RowClique

end A401266Lean
