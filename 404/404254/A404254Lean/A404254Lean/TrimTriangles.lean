import A404254Lean.BookBound

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b u v x y z i j : ℕ}


/-- Retain precisely the edges supported by a third vertex in s. -/
def trim (G : Graph) (s : Vertices) : Graph where
  adj i j := G.adj i j ∧ ∃ k ∈ s, G.adj i k ∧ G.adj j k
  symm := by
    rintro _ _ ⟨e,k,h,r,t⟩
    exact ⟨G.symm e,k,h,t,r⟩
  loop i h := G.loop i h.1

theorem trim_tri {t : Vertices} (h : t ⊆ s) : (G.trim s).tri t ↔ G.tri t := by
  constructor
  · rintro ⟨d,m,e,n,f,o,r,u',v'⟩
    exact ⟨d,m,e,n,f,o,r.1,u'.1,v'.1⟩
  rintro ⟨d,m,e,n,f,o,r,u',v'⟩
  exact ⟨d,m,e,n,f,o,⟨r,f,h o,u',v'⟩,⟨u',e,h n,r,G.symm v'⟩,
    v',d,h m,G.symm r,G.symm u'⟩

/-- No restriction on the independence number is imposed after trimming. -/
structure Reduced (G : Graph) (s : Vertices) : Prop where
  size : s.card = 12
  free : G.free s 4
  hit : G.hits s 7
  book : ∀ {u v}, u ∈ s → v ∈ s → G.adj u v →
    1 ≤ (G.nbr s u ∩ G.nbr s v).card ∧ (G.nbr s u ∩ G.nbr s v).card ≤ 2

theorem Twelve.trim_reduced (g : G.Twelve s) : (G.trim s).Reduced s := by
  refine ⟨g.size,?_,fun t h n => (trim_tri h).mpr (g.hit _ h n),?_⟩
  · exact fun t h c => g.free t h fun _ r _ m d => (c r m d).1
  intro d e m n f
  obtain ⟨de,k,h,r,t⟩ := f
  constructor
  · apply card_pos.mpr
    exact ⟨k,mem_inter.mpr ⟨mem_filter.mpr ⟨h,r,e,n,de,G.symm t⟩,
      mem_filter.mpr ⟨h,t,d,m,G.symm de,G.symm r⟩⟩⟩
  apply le_trans _ (g.book_bound m n de)
  apply card_le_card
  intro l q
  obtain ⟨h₁,h₂⟩ := mem_inter.mp q
  obtain ⟨o,e₁⟩ := mem_filter.mp h₁
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨o,e₁.1⟩,mem_filter.mpr ⟨o,(mem_filter.mp h₂).2.1⟩⟩

theorem Reduced.local_bound (g : G.Reduced s) (h : x ∈ s) :
    ¬G.tri (G.nbr s x) ∧ (G.nbr s x).card ≤ 6 := by
  obtain ⟨f,d⟩ := nbr_small h g.free g.hit
  exact ⟨f,by omega⟩

end A404254Lean.Graph
