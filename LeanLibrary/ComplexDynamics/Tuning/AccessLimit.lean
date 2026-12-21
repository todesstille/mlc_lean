module

public import LeanLibrary.ComplexDynamics.Tuning.AccessExpansion

/-! Landing of an exterior path in disk coordinates under uniform ray tails. -/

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

theorem exterior_direction (hc : c ∈ mandelbrotSet) (h : ContinuousLanding c g)
    (ht : uniformTails g) (hz : 0 ∉ juliaBoundary c)
    (hx : x ∈ filled c) (hf : MapsTo f (Ioi 0) (outside c))
    (hf' : ContinuousOn f (Ioi 0)) (hl : Tendsto f (𝓝[>] 0) (𝓝 x)) :
    ∃ u ∈ allAccess g x, Tendsto (diskCoord g ∘ f) (𝓝[>] 0) (𝓝 u) := by
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), (diskCoord g ∘ f) t ∈ closedBall (0:ℂ) 1 := by
    filter_upwards [self_mem_nhdsWithin] with t hp
    exact ball_subset_closedBall (coord_maps h.chart (hf hp)).1
  have hd := (coord_analytic h.chart).continuousOn.comp hf' hf
  have he : ∀ u ∈ endPoints (diskCoord g ∘ f), RayEnd c g u x := by
    intro u hu
    have hu' := access_cluster h ht hx hf hl hu
    exact ⟨h.chart,hu'.1,hu'.2⟩
  suffices (endPoints (diskCoord g ∘ f)).Subsingleton by
    obtain ⟨u,hu,hu'⟩ := converges_of_subsingleton (isCompact_closedBall _ _) hb this
    exact ⟨u,access_cluster h ht hx hf hl hu,hu'⟩
  refine expanding_endpoints hd hb (fun _ hu => (he _ hu).unit) ?_
  intro n a ha b hbb
  have he' (v : ℂ) (hv : v ∈ endPoints (diskCoord g ∘ f)) :=
    next_end (ray_after (ray_after (he _ hv) hc n) hc 1)
  have hne : quadraticMap c ((quadraticMap c)^[n] x) ≠ 0 := by
    have hi := endpoint_boundary h.chart.toExternalSeries (he' _ ha).unit
      (landing_endpoint (he' _ ha).landing)
    exact fun h0 => hz (h0 ▸ hi)
  exact no_opposite_access h.chart hne _ ⟨(he' _ ha).unit,(he' _ ha).landing⟩ _
    ⟨(he' _ hbb).unit,(he' _ hbb).landing⟩

theorem parabolic_direction (hc : Parabolic n c)
    (hx : x ∈ filled c) (hf : MapsTo f (Ioi 0) (outside c))
    (hf' : ContinuousOn f (Ioi 0)) (hl : Tendsto f (𝓝[>] 0) (𝓝 x)) :
    ∃ u ∈ allAccess (seriesAt c) x,
      Tendsto (diskCoord (seriesAt c) ∘ f) (𝓝[>] 0) (𝓝 u) := by
  have h := LeanLibrary.NeutralChords.parabolic_model hc
  exact exterior_direction h.parameter h.trace h.tails h.regular hx hf hf' hl

end LeanLibrary.Tuning
