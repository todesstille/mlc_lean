module

public import LeanLibrary.ComplexDynamics.Tuning.BoundaryCenters

/-! Simultaneous tuning at limit parameters. No uniqueness of a lift at an
arbitrary boundary point is assumed or inferred from convergence. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicComponents
open LeanLibrary.ReturnLocus LeanLibrary.BoundaryExtension LeanLibrary.ParabolicRoots

namespace Root

variable {P Q : Root} {x y z : ℂ}

theorem acts_functional (hx : P.Acts x y) (hx' : P.Acts x z) : y = z := by
  by_cases h : P = cusp
  · simp [h] at hx hx'
    exact hx.symm.trans hx'
  exact StraightensTo.unique ((acts_iff h).mp hx) (frame h).wake ((acts_iff h).mp hx')

theorem acts_closed (P : Root) : IsClosed {p : ℂ × ℂ | P.Acts p.1 p.2} := by
  by_cases h : P = cusp
  · simp only [h,cusp_acts]
    exact isClosed_eq continuous_fst continuous_snd
  simp only [acts_iff h]
  exact (full_graph_compact (frame h).wake).isClosed

theorem acts_mem (hx : P.Acts x y) (hy : y ∈ componentUnion) : x ∈ componentUnion := by
  by_cases h : P = cusp
  · simpa [← (cusp_acts.mp (h ▸ hx))] using hy
  obtain ⟨n,D,hd,hy⟩ := hy
  obtain ⟨K,hK,_⟩ := component_lift (frame h).wake hd
  exact ⟨_,K,hK.source,hK.preimage.subset ⟨y,hy,(acts_iff h).mp hx⟩⟩

theorem union_subset : componentUnion ⊆ mandelbrotSet := by
  rintro x ⟨n,D,⟨c,_,rfl⟩,hx⟩
  exact closure_minimal ((connectedComponentIn_subset (locus n) c).trans
    ((locus_interior n).trans interior_subset)) isClosed_mandelbrotSet hx

/-- All tunings of a single parameter in an individual component closure. -/
def row (d : componentUnion) (P : Root) : ℂ := (P.acts_unique d.property).choose

theorem row_spec (d : componentUnion) (P : Root) : P.Acts (row d P) d :=
  (P.acts_unique d.property).choose_spec.1

theorem row_mem (d : componentUnion) (P : Root) : row d P ∈ componentUnion :=
  acts_mem (row_spec d P) d.property

@[simp] theorem row_identity (d : componentUnion) : row d cusp = d :=
  cusp_acts.mp (row_spec d cusp)

theorem row_comp (d : componentUnion) (P Q : Root) :
    P.Acts (row d (P.tune Q)) (row d Q) := by
  obtain ⟨z,hz,hz'⟩ := (component_action P Q d.property _).mp (row_spec d (P.tune Q))
  rwa [(Q.acts_unique d.property).unique (row_spec d Q) hz']

/-- Limits are taken simultaneously in every coordinate. -/
def rows : Set (Root → ℂ) := closure (range row)

theorem rows_compact : IsCompact rows := by
  have hk : IsCompact {f : Root → ℂ | ∀ P, f P ∈ mandelbrotSet} :=
    isCompact_pi_infinite (fun _ => isCompact_mandelbrotSet)
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
  rintro _ ⟨d,rfl⟩ P
  exact union_subset (row_mem d P)

theorem rows_spec {f : Root → ℂ} (hf : f ∈ rows) (P Q : Root) :
    P.Acts (f (P.tune Q)) (f Q) := by
  have ct : Continuous (fun g : Root → ℂ => (g (P.tune Q),g Q)) :=
    (continuous_apply _).prodMk (continuous_apply _)
  have hc : IsClosed {g : Root → ℂ | P.Acts (g (P.tune Q)) (g Q)} :=
    (P.acts_closed).preimage ct
  apply closure_minimal _ hc hf
  rintro _ ⟨d,rfl⟩
  exact row_comp d P Q

theorem projected_rows (P : Root) :
    (fun f : Root → ℂ => f P) '' rows =
      closure {x : ℂ | ∃ d ∈ componentUnion, P.Acts x d} := by
  have hc : Continuous (fun f : Root → ℂ => f P) := continuous_apply _
  apply Set.Subset.antisymm
  · rintro _ ⟨f,hf,rfl⟩
    refine closure_minimal ?_ (isClosed_closure.preimage hc) hf
    rintro _ ⟨d,rfl⟩
    exact subset_closure ⟨d,d.property,row_spec d P⟩
  apply closure_minimal _ (rows_compact.image hc).isClosed
  rintro x ⟨d,hd,hx⟩
  exact ⟨row ⟨d,hd⟩,subset_closure ⟨_,rfl⟩,(P.acts_unique hd).unique (row_spec _ _) hx⟩

theorem rows_mem {f : Root → ℂ} (hf : f ∈ rows) (P : Root) :
    f P ∈ closure componentUnion := by
  have h : f P ∈ (fun g : Root → ℂ => g P) '' rows := ⟨f,hf,rfl⟩
  rw [projected_rows] at h
  exact closure_mono (by rintro x ⟨d,hd,hx⟩; exact acts_mem hx hd) h

/-- All compositions at once with a common choice for every product.
The approximants can be taken simultaneously for any finite list. -/
theorem simultaneous (hy : y ∈ closure componentUnion) :
    ∃ f ∈ rows, f cusp = y ∧ (∀ P, f P ∈ closure componentUnion) ∧
      ∀ P Q : Root, P.Acts (f (P.tune Q)) (f Q) := by
  have hi : y ∈ (fun f : Root → ℂ => f cusp) '' rows := by
    rw [projected_rows]
    simpa using hy
  obtain ⟨f,hf,he⟩ := hi
  exact ⟨f,hf,he,rows_mem hf,rows_spec hf⟩

theorem boundary_action (hy : y ∈ frontier mandelbrotSet) :
    ∃ f : Root → ℂ, f cusp = y ∧ (∀ P, f P ∈ closure componentUnion ∧ P.Acts (f P) y) ∧
      ∀ P Q : Root, P.Acts (f (P.tune Q)) (f Q) := by
  obtain ⟨f,_,he,hf,hr⟩ := simultaneous (frontier_component_limit hy)
  refine ⟨f,he,fun P => ⟨hf P,?_⟩,hr⟩
  simpa only [tune_cusp,he] using hr P cusp

/-- The full equivalence at any source approximable *inside the product*
by lifts of closed components. No a priori uniqueness at the target. -/
theorem limit_action (P Q : Root)
    (hx : x ∈ closure {u : ℂ | ∃ d ∈ componentUnion, (P.tune Q).Acts u d}) (y : ℂ) :
    (P.tune Q).Acts x y ↔ ∃ z, P.Acts x z ∧ Q.Acts z y := by
  rw [← projected_rows] at hx
  obtain ⟨f,hf,rfl⟩ := hx
  have hp := rows_spec hf P Q
  have hq : Q.Acts (f Q) (f cusp) := by simpa using rows_spec hf Q cusp
  have hr : (P.tune Q).Acts (f (P.tune Q)) (f cusp) := by
    simpa using rows_spec hf (P.tune Q) cusp
  constructor
  · intro h
    exact ⟨_,hp,acts_functional hr h ▸ hq⟩
  rintro ⟨z,hz,hz'⟩
  obtain rfl := acts_functional hp hz
  exact acts_functional hq hz' ▸ hr

end Root

end LeanLibrary.Tuning
