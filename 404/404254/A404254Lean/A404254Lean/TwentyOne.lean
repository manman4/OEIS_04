import A404254Lean.Fourteen

/-! Final step in the direct lower bound at 21. The three open
non-neighbourhoods have at least 27 incidences, with at most six
repetitions. Equality forces the union to contain all 21 vertices. -/
namespace A404254Lean
open Finset Graph
open scoped Classical

theorem triple_union_bound (A B C : Vertices) :
    A.card + B.card + C.card ≤ (A ∪ B ∪ C).card + (A ∩ B).card +
      (A ∩ C).card + (B ∩ C).card := by
  have r := card_union_add_card_inter A B
  have q := card_union_add_card_inter (A ∪ B) C
  have sub : (A ∪ B) ∩ C ⊆ (A ∩ C) ∪ (B ∩ C) := by
    intro x hx
    obtain ⟨a,c⟩ := mem_inter.mp hx
    exact (mem_union.mp a).elim (fun b => mem_union_left _ (mem_inter.mpr ⟨b,c⟩))
      (fun b => mem_union_right _ (mem_inter.mpr ⟨b,c⟩))
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

namespace Graph
variable {G : Graph} {s u : Vertices} {x y z : ℕ}

def commonMissLE (G : Graph) (s : Vertices) (b : ℕ) :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬G.adj x y → (G.miss s x ∩ G.miss s y).card ≤ b

theorem independent_three_labels (c : u.card = 3) (i : G.indep u) :
    ∃ x ∈ u, ∃ y ∈ u, ∃ z ∈ u, G.compl.adj x y ∧ G.compl.adj x z ∧ G.compl.adj y z :=
  clique_tri (clique_compl_iff.mpr i) c.ge

theorem tight_triple (n : s.card = 21) (d : ∀ v ∈ s, (G.nbr s v).card ≤ 11)
    (b : G.commonMissLE s 2) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (xy : G.compl.adj x y) (xz : G.compl.adj x z) (yz : G.compl.adj y z) :
    (G.nbr s x).card = 11 ∧ (G.nbr s y).card = 11 ∧ (G.nbr s z).card = 11 ∧
    G.miss s x ∪ G.miss s y ∪ G.miss s z = s := by
  have k := triple_union_bound (G.miss s x) (G.miss s y) (G.miss s z)
  have v := b x hx y hy xy.1 xy.2
  have w := b x hx z hz xz.1 xz.2
  have r := b y hy z hz yz.1 yz.2
  have h := union_subset (union_subset (G.miss_subset s x) (G.miss_subset s y)) (G.miss_subset s z)
  have c := card_le_card h
  have dx := d x hx
  have dy := d y hy
  have dz := d z hz
  have ex := G.card_nbr_add_miss hx
  have ey := G.card_nbr_add_miss hy
  have ez := G.card_nbr_add_miss hz
  exact ⟨by omega,by omega,by omega,eq_of_subset_of_card_le h (by omega)⟩

theorem no_twenty_one (n : s.card = 21) (hf : G.free s 5)
    (d : ∀ v ∈ s, (G.nbr s v).card ≤ 11) (b : G.commonMissLE s 2) : False := by
  obtain ⟨u,hu,c,i⟩ := ramsey_fourteen hf (by omega)
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := independent_three_labels c i
  have sx := hu hx
  have deg := (tight_triple n d b sx (hu hy) (hu hz) xy xz yz).1
  obtain ⟨w,hw,cw,iw⟩ := ramsey_nine (nbr_free sx hf) (by omega)
  obtain ⟨a,ha,j,hj,k,hk,aj,ak,jk⟩ := independent_three_labels cw iw
  have sw := Subset.trans hw (nbr_subset ..)
  have all := (tight_triple n d b (sw ha) (sw hj) (sw hk) aj ak jk).2.2.2
  have exc {t : ℕ} (ht : t ∈ w) : x ∉ G.miss s t :=
    fun e => (mem_filter.mp e).2.2 (G.symm (mem_filter.mp (hw ht)).2)
  have e : x ∈ G.miss s a ∪ G.miss s j ∪ G.miss s k := by rw [all]; exact sx
  rcases mem_union.mp e with h|h
  · exact (mem_union.mp h).elim (exc ha) (exc hj)
  · exact exc hk h

end Graph

theorem direct_reduction (step : ∀ (G : Graph) (s : Vertices), s.card = 21 →
    G.free s 5 → G.hits s 7 →
    (∀ v ∈ s, (G.nbr s v).card ≤ 11) ∧ G.commonMissLE s 2) : 7 ≤ F 21 := by
  apply F_lower_iff.mpr
  intro G s n hf h
  obtain ⟨d,b⟩ := step G s n hf h
  exact no_twenty_one n hf d b

theorem last_interval (lo : 7 ≤ F 18) (hi : F 21 ≤ 7)
    {n : ℕ} (l : 18 ≤ n) (r : n ≤ 21) : F n = 7 := squeeze lo hi l r

end A404254Lean
