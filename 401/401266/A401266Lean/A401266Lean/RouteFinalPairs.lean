import A401266Lean.RouteNormalize

/-! After the five crossing edges, choose the two internal pairs in decreasing order of their larger endpoints. The unused points do not have to be smaller than either chosen pair. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace SevenRoutes
variable {R : Points} {E : Family} {k : ℕ}
variable {M N G : Family} {e : ℕ → ℕ}
open RowSearch

def smaller (X : Points) (x y : ℕ) : Points :=
  (X.erase y).filter (fun v => v < x)

def LastTwo (X : Points) (M : Family) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, y < x ∧
    ∃ u ∈ smaller X x y, ∃ v ∈ smaller X x y, v < u ∧ M = {{x,y},{u,v}}

theorem directed_pair {p : Points} (h : p.card = 2) : ∃ x y, y < x ∧ p = {x,y} := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne ne with cmp|cmp
  · exact ⟨y,x,cmp,pair_comm _ _⟩
  · exact ⟨x,y,cmp,rfl⟩

theorem larger_first {x y u v : ℕ} (hx : x ∈ X) (hy : y ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (xy : y < x) (uv : v < u) (ux : u < x) (sep : Disjoint ({x,y} : Points) {u,v}) :
    LastTwo X {{x,y},{u,v}} := by
  have away : y ∉ ({u,v} : Points) := disjoint_left.mp sep (by simp)
  simp only [mem_insert,mem_singleton,not_or] at away
  exact ⟨x,hx,y,hy,xy,u,mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm away.1,hu⟩,ux⟩,
    v,mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm away.2,hv⟩,lt_trans uv ux⟩,uv,rfl⟩

theorem last_two (m : PairsOn X M) (num : M.card = 2) : LastTwo X M := by
  obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp num
  have pm : p ∈ M := by rw [eq]; simp
  have qm : q ∈ M := by rw [eq]; simp
  have sep : Disjoint p q := m.sep pm qm ne
  obtain ⟨x,y,xy,rfl⟩ := directed_pair (m.size _ pm)
  obtain ⟨u,v,uv,rfl⟩ := directed_pair (m.size _ qm)
  have xp := m.sub _ pm
  have uq := m.sub _ qm
  have xu : x ≠ u := fun e => disjoint_left.mp sep (mem_insert_self _ _) (by simp [e])
  rw [eq]
  rcases lt_or_gt_of_ne xu with lt|gt
  · rw [pair_comm]
    exact larger_first (uq (by simp)) (uq (by simp)) (xp (by simp)) (xp (by simp)) uv xy lt sep.symm
  · exact larger_first (xp (by simp)) (xp (by simp)) (uq (by simp)) (uq (by simp)) xy uv gt sep

end SevenRoutes

end A401266Lean
