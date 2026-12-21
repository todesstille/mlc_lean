module

public import LeanLibrary.ComplexDynamics.LiftedPortrait.UnitExp
public import LeanLibrary.ComplexDynamics.LiftedPortrait.DirectionPhase
public import LeanLibrary.ComplexDynamics.LiftedPortrait.Diameter
public import LeanLibrary.ComplexDynamics.LiftedPortrait.PhaseSum
public import LeanLibrary.ComplexDynamics.LiftedPortrait.EndExp
public import LeanLibrary.ComplexDynamics.LiftedPortrait.PhaseClose
public import LeanLibrary.ComplexDynamics.LiftedPortrait.IntegerPhase

public section
noncomputable section

namespace LeanLibrary.LiftedPortrait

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
open LeanLibrary.ParabolicAngleSum

variable {p : ℕ} {u b : ℂ} {α : ℝ}

theorem primary_phases (hp : 0 < p) (hb : IsPrimitiveRoot b p)
    (ha : b = internalRotation α) (hu : periodicDirection p u)
    (hl : landsAt (cardioidParam b) u (b/2)) :
    PhaseCycle (liftedPhases α b u) p u α := by
  obtain ⟨hc,hx,hn,_⟩ := primitive_witness hp hb
  have hh : RayEnd (cardioidParam b) (seriesAt (cardioidParam b)) u (b/2) :=
    ⟨chosen_chart hc,hu.1,hl⟩
  have hi := end_iterate hc hx hh
  refine ⟨?_,?_,phase_sum α (primary_sum hp hb hu hl),phase_close α b hu⟩
  · intro i
    have he := end_exp (hi i) hn
    exact direction_phase ha he (unit_exp (primitive_norm hp hb) (hi i).unit he)
  · intro i j
    exact phase_diameter α (lifted_semicircle (hi i) (hi j) hn)

end LeanLibrary.LiftedPortrait
