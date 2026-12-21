module

public import LeanLibrary.ComplexDynamics.Tuning.ProductDiameter

/-! The full marked return locus is a continuum. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.ReturnLocus LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MilnorUniformization
variable {α β : ℝ} {w c : ℂ} {m : ℕ} {U : Set ℂ}

open Bornology
variable {P Q : Root} {x y : ℂ} {A : Set ℂ}

open LeanLibrary.MandelbrotConnected LeanLibrary.ParameterHeight LeanLibrary.ParameterLevels
open LeanLibrary.ParameterContinuity LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.FullPlaneDomains LeanLibrary.ReturnLocus LeanLibrary.ExteriorWitness
open LeanLibrary.GreenContinuity

/-- Every neighborhood of a boundary point meets every sufficiently
low positive equipotential. -/
theorem frontier_hits_levels (hc : c ∈ frontier mandelbrotSet) (hu : IsOpen U) (hi : c ∈ U) :
    ∀ᶠ n in atTop, (levelCurve (thinLevel n) ∩ U).Nonempty := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hu c hi
  rw [frontier_eq_closure_inter_closure,isClosed_mandelbrotSet.closure_eq] at hc
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hc.2 _ (ball_mem_nhds c hr)
  have he : 0 < parameterHeight z :=
    lt_of_le_of_ne (show 0 ≤ parameterHeight z from Polynomial.dynamicalGreen_nonneg (by simp) z)
      (Ne.symm (mt (height_membership z).mp hz'))
  obtain ⟨hp,_,hl⟩ := thin_data
  filter_upwards [hl.eventually (gt_mem_nhds he)] with n hn
  obtain ⟨x,hx,he⟩ := (convex_ball c r).isPreconnected.intermediate_value
    (mem_ball_self hr) hz continuous_parameter_height.continuousOn
    (show thinLevel n ∈ Icc _ _ from ⟨by rw [(height_membership c).mpr hc.1]; exact (hp n).le,hn.le⟩)
  exact ⟨x,he,hb hx⟩

theorem levels_near_frontier (hu : IsOpen U) (hi : frontier mandelbrotSet ⊆ U) :
    ∀ᶠ n in atTop, levelCurve (thinLevel n) ⊆ U := by
  obtain ⟨hp,ha,hl⟩ := thin_data
  let K := fun n => greenBody (thinLevel n) ∩ (interior mandelbrotSet ∪ U)ᶜ
  have hk (n) : IsCompact (K n) :=
    (compact_body (hp n).le).inter_right (isOpen_interior.union hu).isClosed_compl
  have he : ∃ n, K n = ∅ := by
    by_contra! h
    obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun i => inter_subset_inter (bodies_nested ha (Nat.le_succ i)) Subset.rfl)
      h (hk 0) (fun i => (hk i).isClosed)
    have hm : z ∈ mandelbrotSet := by
      rw [← bodies_intersection hp hl]
      exact mem_iInter.mpr fun i => (mem_iInter.mp hz i).1
    have hn := not_or.mp (mem_iInter.mp hz 0).2
    exact hn.2 (hi ⟨subset_closure hm,hn.1⟩)
  obtain ⟨n,hn⟩ := he
  filter_upwards [eventually_ge_atTop n] with j hj
  intro z hz
  have h : parameterHeight z = thinLevel j := hz
  by_contra h'
  have hm : z ∉ interior mandelbrotSet :=
    fun ht => (hp j).ne (by rw [← h]; exact ((height_membership z).mpr (interior_subset ht)).symm)
  have he : z ∈ K n := ⟨h.le.trans (ha hj),not_or.mpr ⟨hm,h'⟩⟩
  rw [hn] at he
  exact he

theorem mandelbrot_frontier_connected : IsConnected (frontier mandelbrotSet) := by
  refine ⟨⟨_,root_enters_frontier Root.cusp.parabolic⟩,
    (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_frontier).mpr ?_⟩
  intro A B ha hb hi hd
  obtain ⟨U,V,hu,hv,ha',hb',hd'⟩ := normal_separation ha hb hd
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h.1
  obtain ⟨y,hy,hy'⟩ := not_subset.mp h.2
  obtain ⟨n,he,hr,hl⟩ := ((levels_near_frontier (hu.union hv)
    (hi.trans (union_subset_union ha' hb'))).and
    ((frontier_hits_levels hx hv (hb' ((hi hx).resolve_left hx'))).and
    (frontier_hits_levels hy hu (ha' ((hi hy).resolve_right hy'))))).exists
  obtain ⟨z,_,hz⟩ := (connected_level (thin_data.1 n)).isPreconnected U V hu hv he hl hr
  exact disjoint_left.mp hd' hz.1 hz.2

open TauCeti
variable {K B : Set ℂ}

/-- For a closed plane set with connected nonempty frontier, any
separation would discard a nonempty clopen subset of the plane. -/
theorem connected_from_frontier (hk : IsClosed K) (hf : IsConnected (frontier K)) :
    IsConnected K := by
  have side {A B : Set ℂ} (ha : IsClosed A) (hb : IsClosed B)
      (hi : K ⊆ A ∪ B) (hd : Disjoint A B) (he : frontier K ⊆ A) : K ⊆ A := by
    have hc : IsClopen (K ∩ B) := by
      refine ⟨hk.inter hb,?_⟩
      have hh : K ∩ B = interior K ∩ Aᶜ := by
        ext x
        constructor
        · rintro ⟨hx,hx'⟩
          have hn : x ∉ A := fun h => disjoint_left.mp hd h hx'
          exact ⟨Classical.byContradiction fun h => hn (he ⟨subset_closure hx,h⟩),hn⟩
        rintro ⟨hx,hx'⟩
        exact ⟨interior_subset hx,(hi (interior_subset hx)).resolve_left hx'⟩
      rw [hh]
      exact isOpen_interior.inter ha.isOpen_compl
    intro x hx
    apply (hi hx).resolve_right
    intro hb'
    obtain ⟨z,hz⟩ := hf.nonempty
    exact disjoint_left.mp hd (he hz) (show z ∈ K ∩ B by
      rw [hc.eq_univ ⟨x,hx,hb'⟩]; trivial).2
  refine ⟨hf.nonempty.mono hk.frontier_subset,
    (isPreconnected_iff_subset_of_fully_disjoint_closed hk).mpr ?_⟩
  intro A B ha hb hi hd
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_frontier).mp
    hf.isPreconnected A B ha hb (hk.frontier_subset.trans hi) hd with he | he
  · exact Or.inl (side ha hb hi hd he)
  · exact Or.inr (side hb ha (by rw [union_comm]; exact hi) hd.symm he)

theorem Root.locus_connected (P : Root) : IsConnected P.locus := by
  let _ := isConnected_iff_connectedSpace.mp mandelbrot_frontier_connected
  apply connected_from_frontier P.locus_compact.isClosed
  rw [← P.range_atBoundary]
  exact isConnected_range (continuous_subtype_val.comp P.continuous_onFrontier)

theorem return_connected (hw : WakeData α β m w) : IsConnected (returnLocus α β m w) := by
  let P : Root := ⟨w,m+1,(root_portrait hw).1⟩
  exact P.locus_eq hw ▸ P.locus_connected

theorem whole_root_component (hw : WakeData α β m w) :
    rootComponent α β m w = returnLocus α β m w :=
  (return_connected hw).isPreconnected.connectedComponentIn (return_locus_compact hw).2.2

theorem hull_frontier (hk : IsCompact K) (hf : filledHull K = K) :
    filledHull (frontier K) = K := by
  refine subset_antisymm ((filledHull_mono hk.isClosed.frontier_subset).trans hf.subset) ?_
  intro x hx
  by_cases hn : x ∈ interior K
  · apply mem_filledHull_iff.mpr
    apply hk.isBounded.subset
    refine Subset.trans (b:=interior K) ?_ interior_subset
    apply isPreconnected_connectedComponentIn.subset_left_of_subset_union
      isOpen_interior hk.isClosed.isOpen_compl
      (disjoint_left.mpr fun _ hz h => h (interior_subset hz))
    · intro z hz
      have he := connectedComponentIn_subset _ _ hz
      exact or_iff_not_imp_right.mpr fun hi => Classical.byContradiction fun h =>
        he ⟨subset_closure (not_not.mp hi),h⟩
    exact ⟨x,mem_connectedComponentIn (fun h => h.2 hn),hn⟩
  exact subset_filledHull ⟨subset_closure hx,hn⟩

theorem Root.locus_filled (P : Root) : filledHull P.locus = P.locus := by
  by_cases h : P = cusp
  · rw [h,cusp_locus,mandelbrot_full]
  rw [P.locus_eq (Root.frame h).wake]
  exact locus_full (Root.frame h).wake

theorem Root.locus_products (P : Root) :
    filledHull (closure (range fun Q => (P.tune Q).point)) = P.locus := by
  rw [P.closure_products]
  exact hull_frontier P.locus_compact P.locus_filled

theorem Root.product_subset (P Q : Root) : (P.tune Q).locus ⊆ P.locus := by
  rw [← (P.tune Q).locus_products,← P.locus_products]
  apply filledHull_mono
  apply closure_mono
  rintro _ ⟨R,rfl⟩
  exact ⟨Q.tune R,congrArg Root.point (P.tune_assoc Q R).symm⟩

theorem Root.prefix_locus (P Q : Root) :
    Q.locus ⊆ P.locus ↔ ∃ R, P.tune R = Q := by
  constructor
  · intro h
    by_cases hn : P = Root.cusp
    · exact ⟨Q,by rw [hn,Root.cusp_tune]⟩
    rw [Root.prefix_iff hn,← P.locus_eq (Root.frame hn).wake]
    apply h
    exact ⟨Root.cusp.point,isClosed_mandelbrotSet.frontier_subset
      (root_enters_frontier Root.cusp.parabolic),by simpa using Q.acts_point Root.cusp⟩
  rintro ⟨R,rfl⟩
  exact P.product_subset R

end LeanLibrary.Tuning
