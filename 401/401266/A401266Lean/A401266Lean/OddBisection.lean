import A401266Lean.SideCounts

/-! A common auxiliary point joins the two unmatched endpoints. Bisecting the resulting two matchings puts both endpoints on the larger side after deletion. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {W A B : Points} {M N : Family} {a c d : ℕ}

theorem PairsOn.add_dummy (m : PairsOn W M) (ha : a ∉ W) (hc : c ∈ W)
    (free : c ∉ M.biUnion id) :
    PairsOn (insert a W) (insert {a,c} M) := by
  have ext : PairsOn (insert a W) M :=
    ⟨fun p hp => (m.sub _ hp).trans (subset_insert _ _),m.size,m.sep⟩
  exact (ext.augment (mem_sdiff.mpr ⟨mem_insert_self _ _,fun e => ha (m.union_sub e)⟩)
    (mem_sdiff.mpr ⟨mem_insert_of_mem hc,free⟩) (fun e => ha (e.symm ▸ hc))).1

theorem PairsOn.odd_bisect (m : PairsOn W M) (n : PairsOn W N) (cw : W.card = 21)
    (ha : a ∉ W) (hc : c ∈ W) (hd : d ∈ W) (mc : c ∉ M.biUnion id) (nd : d ∉ N.biUnion id) :
    ∃ X Y : Points, X ∪ Y = W ∧ Disjoint X Y ∧ X.card = 11 ∧ Y.card = 10 ∧
      c ∈ X ∧ d ∈ X ∧ Free M X ∧ Free M Y ∧ Free N X ∧ Free N Y := by
  have sz : (insert a W).card = 22 := by rw [card_insert_of_notMem ha,cw]
  obtain ⟨P,Q,e,dis,eq,mp,mq,np,nq⟩ :=
    (m.add_dummy ha hc mc).bisect (n.add_dummy ha hd nd) (by rw [sz])
  have orient : ∃ A B : Points, A ∪ B = insert a W ∧ Disjoint A B ∧ A.card = B.card ∧
      a ∈ B ∧ Free (insert {a,c} M) A ∧ Free (insert {a,c} M) B ∧
      Free (insert {a,d} N) A ∧ Free (insert {a,d} N) B := by
    have hm : a ∈ P ∪ Q := by rw [e]; simp
    rcases mem_union.mp hm with h|h
    · exact ⟨Q,P,(union_comm _ _).trans e,dis.symm,eq.symm,h,mq,mp,nq,np⟩
    · exact ⟨P,Q,e,dis,eq,h,mp,mq,np,nq⟩
  obtain ⟨X,Y,eu,sep,bal,ay,mx,my,nx,ny⟩ := orient
  have ax : a ∉ X := fun h => disjoint_left.mp sep h ay
  have he := card_union_of_disjoint sep
  rw [eu,sz] at he
  have un : X ∪ Y.erase a = W := by
    ext z
    have ez := Finset.ext_iff.mp eu z
    simp only [mem_union,mem_insert,mem_erase] at ez ⊢
    grind
  refine ⟨X,Y.erase a,un,sep.mono_right (erase_subset _ _),by omega,
    by rw [card_erase_of_mem ay]; omega,?_,?_,?_,?_,?_,?_⟩
  · have : c ∈ X ∪ Y := by rw [eu]; exact mem_insert_of_mem hc
    exact (mem_union.mp this).resolve_right (fun h => my _ (mem_insert_self _ _)
      (insert_subset ay (singleton_subset_iff.mpr h)))
  · have : d ∈ X ∪ Y := by rw [eu]; exact mem_insert_of_mem hd
    exact (mem_union.mp this).resolve_right (fun h => ny _ (mem_insert_self _ _)
      (insert_subset ay (singleton_subset_iff.mpr h)))
  · exact fun _ hp => mx _ (mem_insert_of_mem hp)
  · exact fun _ hp sp => my _ (mem_insert_of_mem hp) (sp.trans (erase_subset _ _))
  · exact fun _ hp => nx _ (mem_insert_of_mem hp)
  · exact fun _ hp sp => ny _ (mem_insert_of_mem hp) (sp.trans (erase_subset _ _))

end A401266Lean
