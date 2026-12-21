module

public import LeanLibrary.ComplexDynamics.FixedRayCycle.Defs

public section

namespace LeanLibrary.FixedRayCycle

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn
open LeanLibrary.RayPersistence
open LeanLibrary.AnalyticLanding
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions
open LeanLibrary.ConstantPortrait
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicComponents
open LeanLibrary.FiniteExceptions
open LeanLibrary.CardioidPortrait
open LeanLibrary.PeriodicDirections
open LeanLibrary.MultipleReturnRoot
open LeanLibrary.ClosedComponents
open LeanLibrary.ParabolicAccess
open LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ClosedRay
open LeanLibrary.RayKernel
open LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm
open LeanLibrary.KernelEdges
open LeanLibrary.RayReciprocity
open LeanLibrary.SemicircleLift
open LeanLibrary.DoublingGaps
open LeanLibrary.SingleCycle

theorem orbit_lands {g : ℂ → ℂ} {c x u : ℂ} (h : RayEnd c g u x) (hc : c ∈ mandelbrotSet)
    (hx : quadraticMap c x = x) (p : ℕ) :
    ∀ v ∈ angularOrbit p u, RayEnd c g v x := by
  -- BEGIN PROOF
  rintro _ ⟨i, _, rfl⟩
  have hs := (chosen_chart hc).toExternalSeries
  have hg := h.chart.toExternalSeries
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hl : Tendsto (dynRay g u) (𝓝[>] (0 : ℝ)) (𝓝 x) := h.landing
  have hcanon : landsAt c u x :=
    hl.congr' (ht.mono fun _ ht' => unique_rays hg hs h.unit ht')
  have hf := lands_forward hc h.unit hcanon i (scale_tendsto i)
  have he : (quadraticMap c)^[i] x = x := fixed_iterate hx i
  rw [he] at hf
  have hu := power_direction_norm h.unit i
  refine ⟨h.chart, hu, ?_⟩
  have hlimit : Tendsto (dynRay (seriesAt c) (squareIter i u)) (𝓝[>] (0 : ℝ)) (𝓝 x) := hf
  exact hlimit.congr' (ht.mono fun _ ht' => unique_rays hs hg hu ht')
  -- END PROOF

end LeanLibrary.FixedRayCycle
