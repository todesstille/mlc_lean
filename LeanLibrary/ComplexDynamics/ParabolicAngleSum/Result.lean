module

public import LeanLibrary.ComplexDynamics.ParabolicAngleSum.Telescope
public import LeanLibrary.ComplexDynamics.ParabolicAngleSum.TipIterate
public import LeanLibrary.ComplexDynamics.ParabolicAngleSum.FiniteLimit
public import LeanLibrary.ComplexDynamics.ParabolicAngleSum.EndpointLimit
public import LeanLibrary.ComplexDynamics.ParabolicAngleSum.RealSum
public import LeanLibrary.ComplexDynamics.ParabolicAngleSum.PrimaryDerivative

public section
noncomputable section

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

variable {g : ℂ → ℂ} {c x u b : ℂ} {p : ℕ}

theorem parabolic_angle_sum (h : RayEnd c g u x) (hc : c ∈ mandelbrotSet)
    (hx : quadraticMap c x = x) (hn : x ≠ 0)
    (hp : 0 < p) (hu : periodicDirection p u) (hd : deriv ((quadraticMap c)^[p]) x = 1) :
    ∑ i ∈ Finset.range p, angularLift g x (squareIter i u) = 0 := by
  obtain ⟨B,hB⟩ := disk_log_exists h.chart.toExternalSeries (end_inside h)
  have ht := finite_tip_limit (L := fun i => logTip g x (squareIter i u))
    (tip_iterate h hc hx hn hB) p
  have he := endpoint_tip_limit hu (fun z => increment_telescope B z p) (zero_jump h hB hp hu hd)
  exact angle_from_tip (tendsto_nhds_unique ht he)

theorem primary_sum (hp : 0 < p) (hb : IsPrimitiveRoot b p)
    (hu : periodicDirection p u) (hl : landsAt (cardioidParam b) u (b/2)) :
    ∑ i ∈ Finset.range p, angularLift (seriesAt (cardioidParam b)) (b/2) (squareIter i u) = 0 := by
  obtain ⟨hc,hx,hn,_⟩ := primitive_witness hp hb
  exact parabolic_angle_sum ⟨chosen_chart hc,hu.1,hl⟩ hc hx hn hp hu (primary_derivative hb)

end LeanLibrary.ParabolicAngleSum
