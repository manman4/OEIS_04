import A404152Lean.Support

/-! A homogeneous equation on a cone can meet a strictly positive point
only if it vanishes throughout or sees both signs. -/
namespace A404152Lean.Cone

variable {ι : Type} {R S : Rays ι} {x : Point ι} {L : Row ι}

def Vanishes (R : Rays ι) (L : Row ι) : Prop := ∀ r ∈ R, L r = 0
def Mixed (R : Rays ι) (L : Row ι) : Prop :=
  (∃ r ∈ R, 0 < L r) ∧ ∃ r ∈ R, L r < 0

theorem vanishes_child (v : Vanishes R L) (h : ∀ r ∈ S, Hull R r) : Vanishes S L :=
  fun _ i => (h _ i).vanish v

variable [Fintype ι]

theorem subtract_ray (r : Regular R) (v : Live R) (h : Hull R x) (p : Interior x)
    {y : Point ι} (i : y ∈ R) : ∃ t : ℚ, 0 < t ∧ Hull R (x - t • y) := by
  obtain ⟨t,u,b,_⟩ := subtract_to_face (h.nn r.nonneg) (r.nonneg _ i) (v _ i)
    (fun j _ => mem_supp.mpr (p j))
  exact ⟨t,u,r.subtract h (.mul u.le (.ray i)) b⟩

theorem weak_zero (r : Regular R) (v : Live R) (h : Hull R x) (p : Interior x)
    (e : L x = 0) (w : ∀ u ∈ R, 0 ≤ L u) : Vanishes R L := by
  intro y i
  obtain ⟨t,u,b⟩ := subtract_ray r v h p i
  have q := b.weak w
  rw [map_sub,e,map_smul,smul_eq_mul] at q
  exact le_antisymm (le_of_not_gt (fun z => (mul_pos u z).not_ge (by linarith))) (w _ i)

theorem necessary_signs (r : Regular R) (v : Live R) (h : Hull R x) (p : Interior x)
    (e : L x = 0) (n : ¬ Vanishes R L) : Mixed R L := by
  constructor
  · by_contra no
    have t := weak_zero (L := -L) r v h p (by simp [e])
      (fun u i => by
        rw [LinearMap.neg_apply]
        exact neg_nonneg.mpr (le_of_not_gt fun j => no ⟨u,i,j⟩))
    exact n (fun u i => by simpa using t u i)
  · by_contra no
    exact n (weak_zero r v h p e (fun u i => le_of_not_gt fun j => no ⟨u,i,j⟩))

end A404152Lean.Cone
