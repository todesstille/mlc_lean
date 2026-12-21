module

public import LeanLibrary.ComplexDynamics.MovingDiskLog.Extend
public import LeanLibrary.ComplexDynamics.MovingDiskLog.Normalize
public import LeanLibrary.ComplexDynamics.MovingDiskLog.Pick
public import LeanLibrary.ComplexDynamics.MovingDiskLog.Factors
public import LeanLibrary.ComplexDynamics.MovingDiskLog.Square
public import LeanLibrary.ComplexDynamics.MovingDiskLog.Difference
public import LeanLibrary.ComplexDynamics.MovingDiskLog.Continuous

public section
noncomputable section

namespace LeanLibrary.MovingDiskLog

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

variable {g : ℂ → ℂ} {x u c : ℂ}

theorem chart_log_data (h : RayEnd c g u x) : BasedLog g x (chartLog g x) := by
  obtain ⟨B,hB⟩ := disk_log_exists h.chart.toExternalSeries (end_inside h)
  have he := log_on_disk hB h.chart.analytic.continuousOn 0 (by simp [unitBall])
  have hn : Complex.exp (B 0) = 1 := by simpa [numerator,h.chart.normalized] using he
  exact log_selection ⟨_,log_based hB hn⟩

theorem moving_exp (h : RayEnd c g u x) (k : RayEnd c g (u^2) (quadraticMap c x))
    (z : ℂ) (hz : z ∈ unitBall) :
    Complex.exp (movingIncrement g c x z) = numerator g (-x) z :=
  moving_difference (log_on_disk (chart_log_data k).1 h.chart.analytic.continuousOn _ (square_in_ball hz))
    (log_on_disk (chart_log_data h).1 h.chart.analytic.continuousOn _ hz)
    (moving_factors h.chart.toExternalSeries hz)

end LeanLibrary.MovingDiskLog
