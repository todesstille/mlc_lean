module

public import LeanLibrary.ComplexDynamics.Tuning.AngularSeparation

/-! Boundary values of the inverse external chart along a curve. No periodicity is assumed. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.WindowPullback LeanLibrary.ExteriorSector LeanLibrary.InnerDirections

open LeanLibrary.ExternalUniformization LeanLibrary.ExternalApproximants LeanLibrary.ExteriorCollar
open LeanLibrary.ExternalCoordinate LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.QuadraticRigidity LeanLibrary.FiniteClusterLimit
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.ParabolicTails
open LeanLibrary.ParabolicLanding LeanLibrary.FixedPointAccess LeanLibrary.RayAccumulation
open LeanLibrary.MovingRayTurn LeanLibrary.FullPrimaryPortrait LeanLibrary.JuliaExpansion
open LeanLibrary.CompactAccess LeanLibrary.ClosedRay LeanLibrary.RationalLanding
open LeanLibrary.ParabolicRoots LeanLibrary.ParabolicAccessPeriod LeanLibrary.HyperbolicComponents
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

theorem access_cluster (h : ContinuousLanding c g) (ht : uniformTails g)
    (hx : x ∈ filled c) (hf : MapsTo f (Ioi 0) (outside c))
    (hl : Tendsto f (𝓝[>] 0) (𝓝 x)) (hu : u ∈ endPoints (diskCoord g ∘ f)) :
    u ∈ allAccess g x := by
  obtain ⟨t,hp,hs,he⟩ := sample_endpoint hu
  have hb := hl.comp (tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall hp⟩)
  have ha := lift_approach h.chart hx (b := f ∘ t) (fun i => hf (hp i)) hb
  choose a ha1 ha2 using fun i => radius_representation (ha.domain i)
  have hv : Tendsto a atTop (𝓝 u) := by
    have hr : Tendsto (fun i => (Real.exp (-depth (diskCoord g (f (t i)))) : ℂ)) atTop (𝓝 1) := by
      simpa only [comp_def,neg_zero,Real.exp_zero,ofReal_one] using
        (continuous_ofReal.tendsto _).comp ha.limit.neg.rexp
    have heq : ∀ i, (diskCoord g ∘ f ∘ t) i /
        (Real.exp (-depth (diskCoord g (f (t i)))) : ℂ) = a i := by
      intro i
      exact (div_eq_iff (ofReal_ne_zero.mpr (Real.exp_pos _).ne')).mpr (ha2 i).symm
    have hh := he.div hr one_ne_zero
    rw [div_one] at hh
    exact hh.congr' (Eventually.of_forall heq)
  have hu1 : ‖u‖ = 1 := tendsto_nhds_unique hv.norm (by simpa only [ha1] using
    (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))))
  have hb' := (h.continuous _ ((circle_properties.2 _).mpr hu1)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hv,Eventually.of_forall fun i =>
      (circle_properties.2 _).mpr (ha1 i)⟩)
  suffices traceRay g u = x by exact ⟨hu1,this ▸ h.landing u hu1⟩
  apply tendsto_nhds_unique hb'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T,hT,hbnd⟩ := trace_uniform ht (show 0 < ε/2 by positivity)
  filter_upwards [ha.limit.eventually (gt_mem_nhds hT),Metric.tendsto_nhds.mp hb _ (half_pos hε)]
    with i hi hd
  have hq := hbnd _ (ha1 i) _ (depth_pos (ha.domain i)) hi
  rw [dynRay,ha2 i,comp_apply,(inverse_on h.chart).2 (hf (hp i))] at hq
  exact (dist_triangle _ (f (t i)) _).trans_lt
    ((add_lt_add_of_le_of_lt hq hd).trans_eq (add_halves ε))

end LeanLibrary.Tuning
