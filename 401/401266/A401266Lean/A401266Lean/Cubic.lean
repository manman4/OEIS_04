import A401266Lean.StarFree

/-! In a cubic graph on twelve points, nonadjacent vertices with a common
neighbour extend to an independent four-set. -/
namespace A401266Lean.Graph
open Finset

variable {S T V : Points} {G : Family} {x a b : ℕ}

def closed (G : Family) (V : Points) (x : ℕ) := insert x (adj G V x)

theorem closed_size (hg : G ⊆ V.powersetCard 2) (hd : degree G x = 3) :
    (closed G V x).card = 4 := by
  have hn : x ∉ adj G V x := fun ha => (mem_adj.mp ha).1.1 rfl
  rw [closed,card_insert_of_notMem hn,adj_card hg,hd]

theorem extend_free (hg : G ⊆ V.powersetCard 2) (hx : x ∈ V)
    (hf : Free G S) (ha : ∀ a ∈ S, x ∉ closed G V a) :
    Free G (insert x S) := by
  intro p hp hs
  have hx' : x ∈ p := by
    by_contra hn
    exact hf _ hp fun y hy => (mem_insert.mp (hs hy)).resolve_left (by
      rintro rfl; exact hn hy)
  have he := card_erase_of_mem hx'
  rw [(mem_powersetCard.mp (hg hp)).2] at he
  obtain ⟨z,hz⟩ := card_eq_one.mp he
  obtain ⟨hn,hm⟩ := mem_erase.mp (by rw [hz]; simp : z ∈ p.erase x)
  apply ha z ((mem_insert.mp (hs hm)).resolve_left hn)
  apply mem_insert_of_mem
  apply mem_adj.mpr
  refine ⟨⟨hn.symm,hx⟩,?_⟩
  have eq := insert_erase hx'
  rw [hz,show ({x,z} : Points) = {z,x} by ext; simp [or_comm]] at eq
  rwa [eq]

theorem free_four (hg : G ⊆ V.powersetCard 2) (hv : V.card = 12)
    (hd : ∀ z ∈ V, degree G z = 3) (ha : a ∈ V) (hb : b ∈ V) (hn : a ≠ b)
    (hax : x ∈ adj G V a) (hbx : x ∈ adj G V b) (hab : ({a,b} : Points) ∉ G) :
    ∃ W ⊆ V, W.card = 4 ∧ Free G W := by
  let U := closed G V a ∪ closed G V b
  have hi := card_pos.mpr (show (closed G V a ∩ closed G V b).Nonempty from
    ⟨x,mem_inter.mpr ⟨mem_insert_of_mem hax,mem_insert_of_mem hbx⟩⟩)
  have hu : U.card ≤ 7 := by
    have he := card_union_add_card_inter (closed G V a) (closed G V b)
    rw [closed_size hg (hd a ha),closed_size hg (hd b hb)] at he
    unfold U
    omega
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (V \ U).card by
    have := le_card_sdiff V U
    omega)
  obtain ⟨hc,hcn⟩ := mem_sdiff.mp hc
  have hca : c ∉ closed G V a := fun h => hcn (mem_union_left _ h)
  have hcb : c ∉ closed G V b := fun h => hcn (mem_union_right _ h)
  have hf : Free G {a,b} := by
    intro p hp hs
    have he := eq_of_subset_of_card_le hs (by
      rw [card_eq_two.mpr ⟨_,_,hn,rfl⟩,(mem_powersetCard.mp (hg hp)).2])
    exact hab (he ▸ hp)
  have hf' := extend_free hg hc hf (by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl <;> assumption)
  have ht := card_union_le U (closed G V c)
  rw [closed_size hg (hd _ hc)] at ht
  obtain ⟨d,hd'⟩ := card_pos.mp (show 0 < (V \ (U ∪ closed G V c)).card by
    have := le_card_sdiff V (U ∪ closed G V c)
    omega)
  obtain ⟨hd',hdn⟩ := mem_sdiff.mp hd'
  have avoid : ∀ y ∈ ({c,a,b} : Points), d ∉ closed G V y := by
    intro y hy h
    apply hdn
    simp only [mem_insert,mem_singleton] at hy
    unfold U
    simp only [mem_union]
    rcases hy with rfl|rfl|rfl <;> tauto
  refine ⟨{d,c,a,b},insert_subset hd' (insert_subset hc (insert_subset ha
    (singleton_subset_iff.mpr hb))),?_,extend_free hg hd' hf' avoid⟩
  have nd : d ∉ ({c,a,b} : Points) := fun h => avoid d h (mem_insert_self _ _)
  have ca : c ≠ a := fun e => hca (mem_insert.mpr (.inl e))
  have cb : c ≠ b := fun e => hcb (mem_insert.mpr (.inl e))
  rw [card_insert_of_notMem nd,card_eq_three.mpr ⟨_,_,_,ca,cb,hn,rfl⟩]

end A401266Lean.Graph
