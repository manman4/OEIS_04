import A401266Lean.RouteBase

/-! An encoded row remembers its two anchor partners and the ordered encoding of its internal edges. Distinct rows have different partners in each fixed column. No comparison assumption is imposed on the internal encoding. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace SevenRoutes
variable {R : Points} {E : Family} {k : ℕ}
variable {M N G : Family} {e : ℕ → ℕ}
open RowSearch
variable {i j u : ℕ} {code : ℕ → ℕ} {tail : Family → List ℕ} {p q : Code}

def Encodes (G : Family) (X : Points) (a b i : ℕ) (code : ℕ → ℕ) (tail : Family → List ℕ)
    (p : Code) : Prop :=
  ∃ l ∈ X, ∃ r ∈ X, ∃ N : Family, l ≠ r ∧ (∀ t ∈ N, t ⊆ X) ∧
    row G (base a b X) i = insert {a,l} (insert {b,r} N) ∧ p = ⟨code l,code r,tail N⟩

theorem Encodes.flip (m : Encodes G X a b i code tail p)
    (na : a ∉ X) (nb : b ∉ X) (ni : i ∉ ({a,b} : Points)) :
    Encodes (rename (Equiv.swap a b) G) X a b i code tail p.flip := by
  obtain ⟨l,hl,r,hr,N,ne,sub,eq,rfl⟩ := m
  exact ⟨r,hr,l,hl,N,ne.symm,sub,swap_columns na nb ni hl hr sub eq,rfl⟩

theorem Encodes.swap (m : Encodes G X a b i code tail p)
    (nx : x ∉ base a b X) (ny : y ∉ base a b X) :
    Encodes (rename (Equiv.swap x y) G) X a b (Equiv.swap x y i) code tail p := by
  obtain ⟨l,hl,r,hr,N,ne,sub,eq,rfl⟩ := m
  exact ⟨l,hl,r,hr,N,ne,sub,(swap_row nx ny i).trans eq,rfl⟩

theorem Encodes.different (m : Encodes G X a b i code tail p) (n : Encodes G X a b j code tail q)
    (inj : Set.InjOn code X)
    (sep : Disjoint (row G (base a b X) i) (row G (base a b X) j)) :
    p.l ≠ p.r ∧ p.l ≠ q.l ∧ p.r ≠ q.r := by
  obtain ⟨l,hl,r,hr,N,ne,_,eq,rfl⟩ := m
  obtain ⟨v,hv,w,hw,M,_,_,eq',rfl⟩ := n
  rw [eq,eq'] at sep
  change code l ≠ code r ∧ code l ≠ code v ∧ code r ≠ code w
  refine ⟨fun e => ne (inj hl hr e),?_,?_⟩
  · intro e
    have lv := inj hl hv e
    exact disjoint_left.mp sep (mem_insert_self _ _) (by rw [lv]; simp)
  · intro e
    have rw' := inj hr hw e
    exact disjoint_left.mp sep (mem_insert_of_mem (mem_insert_self _ _)) (by rw [rw']; simp)

theorem row_in_core (hi : i ∈ D) :
    row (restrict H (coreSet a b X D)) (base a b X) i = row H (base a b X) i := by
  ext t
  simp only [mem_row,mem_restrict]
  exact ⟨fun e => ⟨e.1,e.2.1,e.2.2.1⟩,fun e => ⟨e.1,e.2.1,e.2.2,
    insert_subset (mem_union_right _ hi) (e.1.trans subset_union_left)⟩⟩

theorem encode (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23)
    (hc : H.card = 83) (hd : D ⊆ Y) (hi : i ∈ D) (code : ℕ → ℕ) (tail : Family → List ℕ) :
    ∃ p, Encodes (restrict H (coreSet a b X D)) X a b i code tail p := by
  obtain ⟨m,_,_,l,hl,r,hr,_,_,ne,eq⟩ := s.route_choice h hv hc (hd hi)
  exact ⟨_,l,hl,r,hr,_,ne,m.sub,(row_in_core hi).trans eq,rfl⟩

end SevenRoutes

end A401266Lean
