module

public import LeanLibrary.ComplexDynamics.MovingRayTurn.Defs

public section

namespace LeanLibrary.MovingRayTurn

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
open LeanLibrary.FixedRayCycle
open LeanLibrary.PrimaryPortrait
open LeanLibrary.CyclicOrder
open LeanLibrary.MonotoneExpansion
open LeanLibrary.OrderedReturn
open LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DiskOmission LeanLibrary.RayTestDisk LeanLibrary.RayOmission LeanLibrary.MultiplierComparison
open LeanLibrary.FundamentalRayArc
open LeanLibrary.ParabolicRayArc
open LeanLibrary.VanishingArgument
open LeanLibrary.RayLogCocycle
open LeanLibrary.ParabolicAngleSum LeanLibrary.PrimaryWake LeanLibrary.RepellingOrbitTips
open LeanLibrary.MovingDiskLog

theorem ray_after {g : ℂ → ℂ} {c x u : ℂ} (h : RayEnd c g u x)
    (hc : c ∈ mandelbrotSet) (i : ℕ) :
    RayEnd c g (squareIter i u) ((quadraticMap c)^[i] x) := by
  -- BEGIN PROOF
  have hn := power_direction_norm h.unit i
  have hl := LeanLibrary.GapParameters.chart_independent hc h
  have ht := lands_forward hc h.unit hl i (scale_tendsto i)
  refine ⟨h.chart, hn, ?_⟩
  change Tendsto (dynRay (seriesAt c) (squareIter i u)) (𝓝[>] (0 : ℝ))
    (𝓝 ((quadraticMap c)^[i] x)) at ht
  change Tendsto (dynRay g (squareIter i u)) (𝓝[>] (0 : ℝ)) (𝓝 ((quadraticMap c)^[i] x))
  apply ht.congr'
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0 := self_mem_nhdsWithin
  filter_upwards [hp] with t ht'
  exact unique_rays (chosen_chart hc).toExternalSeries h.chart.toExternalSeries hn ht'
  -- END PROOF

end LeanLibrary.MovingRayTurn
