import A401266Lean.PairCompletion

/-! Suppressing a pair in the first matching joins its two external partners in the second matching. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

abbrev RelationOnPoints := ℕ → ℕ → Prop

structure PairRule (V : Points) (R : RelationOnPoints) : Prop where
  sym : ∀ a ∈ V, ∀ b ∈ V, R a b → R b a
  loop : ∀ a ∈ V, ¬ R a a
  uniq : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, R a b → R a c → b = c

def paired (M : Family) : RelationOnPoints := fun a b => a ≠ b ∧ ({a,b} : Points) ∈ M

theorem PairsOn.rule {M : Family} (g : PairsOn V M) : PairRule V (paired M) := by
  constructor
  · intro a _ b _ h
    exact ⟨h.1.symm,by rw [pair_comm]; exact h.2⟩
  · exact fun _ _ h => h.1 rfl
  intro a _ b _ c _ hb hc
  have e : ({a,b} : Points) = {a,c} := by
    by_contra hn
    exact disjoint_left.mp (g.sep hb.2 hc.2 hn) (mem_insert_self _ _) (mem_insert_self _ _)
  have hm : b ∈ ({a,c} : Points) := by rw [← e]; simp
  exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hb.1.symm)

theorem PairsOn.partner {M : Family} (g : PairsOn V M) (he : M.biUnion id = V)
    (hx : x ∈ V) : ∃ y ∈ V, paired M x y := by
  rw [← he] at hx
  obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp (g.size _ hp)
  change x ∈ ({a,b} : Points) at hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨b,g.sub _ hp (by simp),ab,hp⟩
  · exact ⟨a,g.sub _ hp (by simp),ab.symm,by rw [pair_comm]; exact hp⟩

def shortcut (R : RelationOnPoints) (x y : ℕ) : RelationOnPoints :=
  fun a b => R a b ∨ (R a x ∧ R b y) ∨ (R a y ∧ R b x)

def avoids (R : RelationOnPoints) (A : Points) := ∀ a ∈ A, ∀ b ∈ A, ¬ R a b

namespace PairRule
variable {R : RelationOnPoints} {W : Points} (h : PairRule V R)
include h

theorem smaller (hs : W ⊆ V) : PairRule W R :=
  ⟨fun a ha b hb => h.sym a (hs ha) b (hs hb),fun a ha => h.loop a (hs ha),
    fun a ha b hb c hc => h.uniq a (hs ha) b (hs hb) c (hs hc)⟩

theorem shortened (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y)
    (hs : W ⊆ V) (nx : x ∉ W) (ny : y ∉ W) : PairRule W (shortcut R x y) := by
  constructor
  · intro a ha b hb h1
    rcases h1 with e|e|e
    · exact Or.inl (h.sym a (hs ha) b (hs hb) e)
    · exact Or.inr (Or.inr e.symm)
    · exact Or.inr (Or.inl e.symm)
  · intro a ha h1
    rcases h1 with e|e|e
    · exact h.loop a (hs ha) e
    · exact ne (h.uniq _ (hs ha) _ hx _ hy e.1 e.2)
    · exact ne (h.uniq _ (hs ha) _ hx _ hy e.2 e.1)
  intro a ha b hb c hc h1 h2
  have ua := h.uniq a (hs ha)
  have same (z : ℕ) (hz : z ∈ V) (bz : R b z) (cz : R c z) : b = c :=
    h.uniq z hz b (hs hb) c (hs hc) (h.sym b (hs hb) z hz bz) (h.sym c (hs hc) z hz cz)
  rcases h1 with u|u|u <;> rcases h2 with v|v|v
  · exact ua _ (hs hb) _ (hs hc) u v
  · exact (nx ((ua _ (hs hb) _ hx u v.1) ▸ hb)).elim
  · exact (ny ((ua _ (hs hb) _ hy u v.1) ▸ hb)).elim
  · exact (nx ((ua _ (hs hc) _ hx v u.1) ▸ hc)).elim
  · exact same _ hy u.2 v.2
  · exact (ne (ua _ hx _ hy u.1 v.1)).elim
  · exact (ny ((ua _ (hs hc) _ hy v u.1) ▸ hc)).elim
  · exact (ne (ua _ hx _ hy v.1 u.1)).elim
  · exact same _ hx u.2 v.2

theorem extend (hx : x ∈ V) (hs : W ⊆ V) (ha : avoids R W)
    (hn : ¬∃ z ∈ W, R z x) : avoids R (insert x W) := by
  intro a h1 b h2 e
  rcases mem_insert.mp h1 with rfl|ma <;> rcases mem_insert.mp h2 with rfl|mb
  · exact h.loop _ hx e
  · exact hn ⟨_,mb,h.sym _ hx _ (hs mb) e⟩
  · exact hn ⟨_,ma,e⟩
  · exact ha _ ma _ mb e

end PairRule

end A401266Lean
