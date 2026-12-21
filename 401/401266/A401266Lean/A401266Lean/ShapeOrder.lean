import A401266Lean.ShapeCore

/-! A simultaneous exchange of the two anchors reverses every encoded row. Comparing sorted rows keeps an orientation even in a tie. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}

noncomputable def sortedRows (D : Points) (f : ℕ → Code) :=
  (D.image fun i => (f i).key).toList.mergeSort (fun p q => decide (p ≤ q))

theorem exchange_code {code : ℕ → ℕ} {tail : Family → List ℕ} {p : Code}
    (m : Encodes H X a b x code tail p) : Encodes H X b a x code tail p.flip := by
  obtain ⟨l,hl,r,hr,N,ne,sub,eq,rfl⟩ := m
  refine ⟨r,hr,l,hl,N,ne.symm,sub,?_,rfl⟩
  rw [show base b a X = base a b X from insert_comm b a X,eq,insert_comm]

theorem normalize (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23)
    (hc : H.card = 83) (dy : D ⊆ Y) (code : ℕ → ℕ) (tail : Family → List ℕ) :
    ∃ a' b' c' d', ∃ f : ℕ → Code, ((a',b',c',d') = (a,b,c,d) ∨ (a',b',c',d') = (b,a,d,c)) ∧
      Sides V H a' b' c' d' X Y ∧ (∀ i ∈ D, Encodes H X a' b' i code tail (f i)) ∧
      sortedRows D f ≤ sortedRows D (fun i => (f i).flip) := by
  have each (i : ℕ) : ∃ p, i ∈ D → Encodes H X a b i code tail p := by
    by_cases hi : i ∈ D
    · obtain ⟨m,_,_,l,hl,r,hr,_,_,ne,eq⟩ := s.route_choice h hv hc (dy hi)
      exact ⟨_,fun _ => ⟨l,hl,r,hr,_,ne,m.sub,eq,rfl⟩⟩
    · exact ⟨⟨0,0,[]⟩,fun hi' => (hi hi').elim⟩
  choose f hf using each
  rcases le_total (sortedRows D f) (sortedRows D (fun i => (f i).flip)) with le|le
  · exact ⟨a,b,c,d,f,Or.inl rfl,s,hf,le⟩
  · exact ⟨b,a,d,c,fun i => (f i).flip,Or.inr rfl,s.exchange,
      fun i hi => exchange_code (hf i hi),le⟩

theorem key_inj (s : Sides V H a b c d X Y) (h : System V H) (dy : D ⊆ Y)
    {code : ℕ → ℕ} {tail : Family → List ℕ} {f : ℕ → Code} (inj : Set.InjOn code X)
    (hf : ∀ i ∈ D, Encodes H X a b i code tail (f i)) :
    Set.InjOn (fun i => (f i).key) D := by
  intro i hi j hj eq
  by_contra ne
  have o : Oriented V H a b c d Y X := Or.inr s
  have ni : i ∉ base a b X := by rw [o.base_eq]; simp [dy hi]
  have no := ((hf i hi).different (hf j hj) inj (h.rows_disjoint ni ne)).2.1
  simp only [Code.key,List.cons.injEq] at eq
  exact no (Nat.add_left_cancel eq.1)

end LastShapes

end A401266Lean
