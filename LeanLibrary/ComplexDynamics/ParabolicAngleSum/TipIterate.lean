module

public import LeanLibrary.ComplexDynamics.ParabolicAngleSum.Defs

public section

namespace LeanLibrary.ParabolicAngleSum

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

theorem tip_iterate {g B : ℂ → ℂ} {c x u : ℂ} (h : RayEnd c g u x)
    (hc : c ∈ mandelbrotSet) (hx : quadraticMap c x = x) (hn : x ≠ 0)
    (hB : diskLog g x B) (i : ℕ) :
    Tendsto (fun t => logIncrement B (squareIter i (radiusPoint u t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (logTip g x (squareIter i u))) := by
  -- BEGIN PROOF
  have hs : Tendsto (fun t : ℝ => 2 ^ i * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : ContinuousAt (fun t : ℝ => 2 ^ i * t) 0 :=
        continuousAt_const.mul continuousAt_id
      simpa only [mul_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun t ht =>
        show 0 < 2 ^ i * t from mul_pos (by positivity) ht
  refine ((tip_limit (end_iterate hc hx h i) hx hn hB).comp hs).congr' ?_
  exact Eventually.of_forall fun t => by
    change logIncrement B (radiusPoint (squareIter i u) (2 ^ i * t)) =
      logIncrement B (squareIter i (radiusPoint u t))
    rw [ray_power]
  -- END PROOF

end LeanLibrary.ParabolicAngleSum
