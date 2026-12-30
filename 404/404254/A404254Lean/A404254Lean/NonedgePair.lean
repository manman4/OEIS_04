import A404254Lean.ChartAntipodes

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
variable {f : ℕ → ℕ}

def sharedRing (i j : ℕ) := (ring5 i).filter (fun t => ico j t = true)

set_option maxHeartbeats 3200000 in
theorem commonPairTable : ∀ i j : Fin 12,
    i.val ≠ j.val → ico i j = false → j.val ≠ opposite i →
    (sharedRing i j).card = 2 ∧
    ∀ u ∈ sharedRing i j, ∀ v ∈ sharedRing i j, u ≠ v → ico u v = true := by
  decide +kernel

theorem commonPair (m : i ∈ base) (n : j ∈ base) (d : i ≠ j) (off : ¬I.adj i j)
    (o : j ≠ opposite i) :
    (I.nbr base i ∩ I.nbr base j).card = 2 ∧ I.clique (I.nbr base i ∩ I.nbr base j) := by
  have eq : I.nbr base i ∩ I.nbr base j = sharedRing i j := by
    ext t
    simp [I,nbr,sharedRing,ring5,and_assoc]
    exact fun a' _ _ => a'
  rw [eq]
  have h : ico i j = false := by
    change ¬ico i j = true at off
    simpa using off
  have c := commonPairTable ⟨i,mem_range.mp m⟩ ⟨j,mem_range.mp n⟩ d h o
  exact ⟨c.1,fun _ a' _ b' v' => c.2 _ a' _ b' v'⟩

theorem Chart.sharedImage (r : G.Chart s f) (m : i ∈ base) (n : j ∈ base) :
    (I.nbr base i ∩ I.nbr base j).image f = G.nbr s (f i) ∩ G.nbr s (f j) := by
  ext y
  constructor
  · intro h
    obtain ⟨l,q',rfl⟩ := mem_image.mp h
    obtain ⟨a',b'⟩ := mem_inter.mp q'
    obtain ⟨l',e⟩ := mem_filter.mp a'
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨r.onBase l',(r.chartEdge m l').mpr e⟩,
      mem_filter.mpr ⟨r.onBase l',(r.chartEdge n l').mpr (mem_filter.mp b').2⟩⟩
  intro h
  obtain ⟨a',b'⟩ := mem_inter.mp h
  obtain ⟨l,l',rfl⟩ := r.indexOf (mem_filter.mp a').1
  exact mem_image_of_mem _ (mem_inter.mpr ⟨mem_filter.mpr ⟨l',(r.chartEdge m l').mp
    (mem_filter.mp a').2⟩,mem_filter.mpr ⟨l',(r.chartEdge n l').mp (mem_filter.mp b').2⟩⟩)

theorem Chart.commonClique (r : G.Chart s f) (m : i ∈ base) (n : j ∈ base)
    (d : i ≠ j) (off : ¬I.adj i j) (o : j ≠ opposite i) :
    (G.nbr s (f i) ∩ G.nbr s (f j)).card = 2 ∧
    G.clique (G.nbr s (f i) ∩ G.nbr s (f j)) := by
  rw [← r.sharedImage m n]
  have sub : I.nbr base i ∩ I.nbr base j ⊆ base := fun _ a' => (mem_filter.mp (mem_inter.mp a').1).1
  have t' := r.toRelabel.sub sub
  rw [t'.size,t'.cliques]
  exact commonPair m n d off o

end A404254Lean.Graph
