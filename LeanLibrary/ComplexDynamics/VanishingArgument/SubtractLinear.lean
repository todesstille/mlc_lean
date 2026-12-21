module

public import LeanLibrary.ComplexDynamics.VanishingArgument.Defs

public section

namespace LeanLibrary.VanishingArgument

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

theorem subtract_linear {D : ℝ} {B : ℂ → ℂ} {u : ℂ}
    (ht : Tendsto (fun t => alongLog B u (D*t) - alongLog B u t)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun t => B (radiusPoint u (D*t)) - B (radiusPoint u t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  -- BEGIN PROOF
  have hc : Continuous (fun t : ℝ => ((D * t : ℝ) : ℂ) - (t : ℂ)) := by fun_prop
  have hl : Tendsto (fun t : ℝ => ((D * t : ℝ) : ℂ) - (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hz : Tendsto (fun t : ℝ => ((D * t : ℝ) : ℂ) - (t : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero, Complex.ofReal_zero, sub_zero] using hc.tendsto 0
    exact hz.mono_left nhdsWithin_le_nhds
  have hlim := ht.sub hl
  simp only [sub_zero] at hlim
  refine hlim.congr fun t => ?_
  unfold alongLog
  ring
  -- END PROOF

end LeanLibrary.VanishingArgument
