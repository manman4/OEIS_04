import A404254Lean.RootCriterion

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

/-! The abstract recursion filters by admissibility. Relate that filter
to the explicit pair branch for each surviving suffix option. -/
variable {J : Graph} {X Y : Vertices}

theorem fixed_fit (r : Relabel G J s id) (a : G.fit s d) : J.fit s d := by
  have b := r.fit_image a
  rwa [image_id] at b

theorem reuse_ready (r : Relabel G J s id) (a : G.ready s v d Y)
    (off : y ∉ s) (e : J.nbr s y = Y) : J.fit (insert y s) d := by
  let x := slot s
  have j : Relabel J G s id :=
    ⟨r.inj,fun i hi k hk => (r.edge _ hi _ hk).symm⟩
  have hz : x ∉ s.image id := by rw [image_id]; exact slot_free _
  obtain ⟨g,_,_,q,u⟩ := extend_relabel j off hz
  rw [image_id] at u
  rw [e,image_id] at q
  obtain ⟨f,p,w⟩ := iso_symm (show iso J (G.attach x Y) (insert y s) (insert x s)
    from ⟨g,q,u⟩)
  rw [← w]
  exact p.fit_image a.2.2

theorem restrict_attach (G : Graph) (s X : Vertices) (hx : x ∉ s) (hy : y ∉ s)
    (Y : Vertices) :
    Relabel G ((G.attach x X).attach y Y) s id := by
  have a := attach_old hx X G
  have b := attach_old hy Y (G.attach x X)
  exact ⟨a.inj,fun _ i _ j => (b.edge _ i _ j).trans (a.edge _ i _ j)⟩

theorem second_test (hv : v ∈ s) (a : G.ready s v d X) (b : G.ready s v d Y)
    (ad : G.admissible (G.nbr s v)) (t : M = insert (slot s) Y ∨ M = Y) :
    let x := slot s
    let y := slot (insert x s)
    let J := (G.attach x X).attach y M
    (G.attach x X).ready (insert x s) v d M ↔ J.branch (s.erase v) v x y d := by
  intro x y J
  have hx : x ∉ s := slot_free _
  have off : y ∉ insert x s := slot_free _
  have hy : y ∉ s := fun i => off (mem_insert_of_mem i)
  have xy : x ≠ y := fun i => off (mem_insert.mpr (.inl i.symm))
  have sub : M ⊆ insert x s := by
    rcases t with rfl|rfl
    · exact insert_subset_insert x b.1
    · exact Subset.trans b.1 (subset_insert ..)
  have xv : v ≠ x := fun h => hx (h ▸ hv)
  have m : v ∉ M := by
    rcases t with rfl|rfl
    · exact fun e => b.2.1 ((mem_insert.mp e).resolve_left xv)
    · exact b.2.1
  have r : Relabel G J s id := restrict_attach G s X hx hy M
  have j : J.nbr s y = Y := by
    have q : J.nbr (insert x s) y = M := attach_nbr off sub _
    rw [J.nbr_inter (subset_insert x s) y,q]
    ext i
    by_cases h : i ∈ Y
    · have inM : i ∈ M := by
        rcases t with rfl|rfl
        · exact mem_insert_of_mem h
        · exact h
      simp [h,b.1 h,inM]
    · by_cases k : i ∈ s
      · have n : i ≠ x := fun w => hx (w ▸ k)
        rcases t with rfl|rfl <;> simp [h,show i ≠ slot s from n]
      · simp [h,k]
  have u : J.fit (insert x s) d := fixed_fit (attach_old off _ _) a.2.2
  have w := reuse_ready r b hy j
  have e : ¬J.adj x v := by
    have p := attach_old off M (G.attach x X)
    intro h
    have l := (p.edge x (mem_insert_self ..) v (mem_insert_of_mem hv)).mp h
    exact a.2.1 ((attach_row (fun i => hx (a.1 i)) G v).1.mp l)
  have l : ¬J.adj y v := fun h => b.2.1 (j ▸ mem_filter.mpr ⟨hv,h⟩)
  have q := adm_relabel (r.sub (G.nbr_subset s v)) ad
  rw [image_id] at q
  have ne := r.neighbours hv
  simp only [image_id,id_eq] at ne
  have eq : J.nbr (s.erase v) v = G.nbr s v := by
    rw [← ne]
    ext i
    by_cases h : i = v
    · subst i
      simp [nbr,J.loop]
    · simp [nbr,h]
  have z := branch_iff (G:=J) (s:=s.erase v) (x:=x) (y:=y) (v:=v) (d:=d)
    (by rwa [insert_erase hv]) (by rwa [insert_erase hv]) (notMem_erase v s)
    (by rwa [insert_erase hv]) (by rwa [insert_erase hv]) xy e l (by rwa [eq])
  rw [insert_erase hv] at z
  exact ⟨fun h => z.mpr h.2.2,fun h => ⟨sub,m,z.mp h⟩⟩

end A404254Lean.Graph
