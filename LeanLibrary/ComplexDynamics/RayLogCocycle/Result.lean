module

public import LeanLibrary.ComplexDynamics.RayLogCocycle.Factor
public import LeanLibrary.ComplexDynamics.RayLogCocycle.Increment
public import LeanLibrary.ComplexDynamics.RayLogCocycle.IncrementContinuous
public import LeanLibrary.ComplexDynamics.RayLogCocycle.RadialUniqueness
public import LeanLibrary.ComplexDynamics.RayLogCocycle.RadialExp
public import LeanLibrary.ComplexDynamics.RayLogCocycle.RadialContinuity
public import LeanLibrary.ComplexDynamics.RayLogCocycle.RadialLimit
public import LeanLibrary.ComplexDynamics.RayLogCocycle.ZeroJump

public section
noncomputable section

namespace LeanLibrary.RayLogCocycle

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

variable {g B : ℂ → ℂ} {c x u : ℂ}

theorem tip_limit (h : RayEnd c g u x) (hx : quadraticMap c x = x) (hn : x ≠ 0)
    (hB : diskLog g x B) :
    Tendsto (fun t => logIncrement B (radiusPoint u t)) (𝓝[>] (0 : ℝ)) (𝓝 (logTip g x u)) := by
  have hp := ray_log_path h (negative_end h) (opposite_tip hn)
  have hc := radial_continuity h.unit (increment_continuous hB)
  have hi := fun z (hz : z ∈ unitBall) =>
    increment_exp hB hz (numerator_factor h.chart.toExternalSeries hx hz) h.chart.normalized
  apply radial_limit hp.continuous
  apply radial_uniqueness hp.continuous hc
  · rw [hp.initial,(radius_ends u).1]
    simp [logIncrement]
  · intro s hs
    exact (hp.identity s).trans (radial_exp h hi s hs)

end LeanLibrary.RayLogCocycle
