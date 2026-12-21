module

public import LeanLibrary.ComplexDynamics.ParabolicRayArc.Defs

public section

namespace LeanLibrary.ParabolicRayArc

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

theorem arc_close {γ : ℝ → ℂ} {f : ℂ → ℂ} {C D : ℝ} {x : ℂ}
    (ht : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[≠] x))
    (hl : Tendsto (fun z => C * jumpRatio (f^[2]) x z) (𝓝[≠] x) (𝓝 0))
    (hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc t (D*t),
      ‖angularQuotient γ x t s - 1‖ ≤ C * jumpRatio (f^[2]) x (γ t)) :
    shortArc γ x D := by
  -- BEGIN PROOF
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), C * jumpRatio (f^[2]) x (γ t) < 1 :=
    (hl.comp ht).eventually (gt_mem_nhds zero_lt_one)
  unfold shortArc
  filter_upwards [hr, hsmall] with t hbound htSmall
  intro s hs
  exact (hbound s hs).trans_lt htSmall
  -- END PROOF

end LeanLibrary.ParabolicRayArc
