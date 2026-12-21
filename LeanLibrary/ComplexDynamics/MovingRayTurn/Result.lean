module

public import LeanLibrary.ComplexDynamics.MovingRayTurn.Next
public import LeanLibrary.ComplexDynamics.MovingRayTurn.Step
public import LeanLibrary.ComplexDynamics.MovingRayTurn.Exponent
public import LeanLibrary.ComplexDynamics.MovingRayTurn.Radial
public import LeanLibrary.ComplexDynamics.MovingRayTurn.Boundary
public import LeanLibrary.ComplexDynamics.MovingRayTurn.Normalization

public section
noncomputable section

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

variable {g : ℂ → ℂ} {c x u : ℂ}

theorem moving_tip (h : RayEnd c g u x) (hc : c ∈ mandelbrotSet) (hn : x ≠ 0) :
    Tendsto (fun t => movingIncrement g c x (radiusPoint u t)) (𝓝[>] (0:ℝ))
      (𝓝 (logTip g x u)) := by
  have k := next_end (ray_after h hc 1)
  have hp := ray_log_path h (negative_end h) (opposite_tip hn)
  have ha := chart_log_data h
  have hb := chart_log_data k
  have hm := moving_radial h.unit (moving_continuous ha hb (fun _ hz => square_in_ball hz))
  apply moving_boundary hp.continuous
  apply radial_uniqueness hp.continuous hm
  · rw [hp.initial,(radius_ends u).1,move_at_origin ha hb]
  · intro s hs
    exact (hp.identity s).trans (path_exp_numerator h (moving_exp h k) s hs)

end LeanLibrary.MovingRayTurn
