import A401266Lean.RouteOrbit

/-! The actual route supplies a table passing the Python order tests, possibly after a permutation of the core fixing the eleven-point side pointwise. The two alternatives use only the exchange of the two rows of the same prescribed degree. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace SevenRoutes
variable {R : Points} {E : Family} {k : ℕ}
variable {M N G : Family} {e : ℕ → ℕ}
open RowSearch
variable {i j u : ℕ} {code : ℕ → ℕ} {tail : Family → List ℕ} {t : Table}

def Ordered (k : ℕ) (z : Table) : Prop :=
  if k = 4 then z.u.l < z.u.r ∧ z.u.l < z.v.l ∧ z.u.l ≤ z.v.r ∧ z.key ≤ z.front.flip.key
  else z.u.l < z.u.r ∧ z.v.l < z.w.l

theorem Admits.normalize (m : Admits T X G R E a b i j u code tail t)
    (s : Slots T X a b i j u) (sep : t.distinct) (k : ℕ) :
    ∃ z, Admits T X G R E a b i j u code tail z ∧ Ordered k z := by
  by_cases mode : k = 4
  · obtain ⟨z,hz,ok⟩ := t.type_one sep
    refine ⟨z,?_,by simpa only [Ordered,if_pos mode] using ok⟩
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact m
    · exact m.flip s
    · exact m.front s
    · exact (m.front s).flip s
  · obtain ⟨z,hz,ok⟩ := t.other_types sep
    refine ⟨z,?_,by simpa only [Ordered,if_neg mode] using ok⟩
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact m
    · exact m.flip s
    · exact m.back s
    · exact (m.back s).flip s

theorem Route.normalized (g : Route Y (restrict H Y) D R E k)
    (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23)
    (hc : H.card = 83) (ha : alpha V H ≤ 8)
    (hi : i ∈ D) (hj : j ∈ D) (hu : u ∈ D) (ij : i ≠ j) (iu : i ≠ u) (ju : j ≠ u)
    (inj : Set.InjOn code X) (tail : Family → List ℕ) :
    let T := coreSet a b X D
    ∃ z, Admits T X (restrict H T) R E a b i j u code tail z ∧ Ordered k z := by
  let T := coreSet a b X D
  let G := restrict H T
  have o : Oriented V H a b c d Y X := Or.inr s
  have out (z : ℕ) (m : z ∈ D) : z ∈ T \ base a b X :=
    mem_sdiff.mpr ⟨mem_union_right _ m,fun e => disjoint_left.mp (o.separate g.sub) e m⟩
  have slots : Slots T X a b i j u :=
    ⟨mem_sdiff.mpr ⟨by simp [T,coreSet,base],fun e => o.flip.root_away e (by simp)⟩,
      mem_sdiff.mpr ⟨by simp [T,coreSet,base],fun e => o.flip.root_away e (by simp)⟩,
      out i hi,out j hj,out u hu,ij,iu,ju⟩
  obtain ⟨p,hp⟩ := encode s h hv hc g.sub hi code tail
  obtain ⟨q,hq⟩ := encode s h hv hc g.sub hj code tail
  obtain ⟨w,hw⟩ := encode s h hv hc g.sub hu code tail
  have sys := h.restrictTo T
  have fg : rename (Equiv.refl ℕ) G = G := by simp [rename]
  have entry : Admits T X G R E a b i j u code tail ⟨p,q,w⟩ := by
    refine ⟨Equiv.refl _,by simp,fun _ _ => rfl,?_⟩
    rw [fg]
    exact ⟨⟨_,g.test s h hv ha⟩,hp,hq,hw⟩
  obtain ⟨np,pq,pq'⟩ := hp.different hq inj (sys.rows_disjoint (mem_sdiff.mp (out _ hi)).2 ij)
  obtain ⟨nq,qw,qw'⟩ := hq.different hw inj (sys.rows_disjoint (mem_sdiff.mp (out _ hj)).2 ju)
  exact entry.normalize slots ⟨np,nq,pq,pq',qw,qw'⟩ k

end SevenRoutes

end A401266Lean
