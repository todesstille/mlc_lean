module

public import LeanLibrary.ComplexDynamics.UnitFractionOrbit.Run
public import LeanLibrary.ComplexDynamics.UnitFractionOrbit.TwoRuns
public import LeanLibrary.ComplexDynamics.UnitFractionOrbit.Join
public import LeanLibrary.ComplexDynamics.UnitFractionOrbit.ReadAngle
public import LeanLibrary.ComplexDynamics.UnitFractionOrbit.RecoverRay
public import LeanLibrary.ComplexDynamics.UnitFractionOrbit.Multiplier
public import LeanLibrary.ComplexDynamics.UnitFractionOrbit.OrbitPhase
public import LeanLibrary.ComplexDynamics.UnitFractionOrbit.Nondegenerate

public section
noncomputable section

namespace LeanLibrary.UnitFractionOrbit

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
open LeanLibrary.LiftedPortrait
open LeanLibrary.PortraitCarries

variable {p : ℕ} {r : ℕ → ℝ} {u : ℂ}

theorem contains_first (hp : 1 < p) (h : PhaseCycle r p u (1/p)) :
    ∃ i : ℕ, squareIter i u = firstDirection p := by
  obtain ⟨j,hj,ho,hz⟩ := single_carry hp h
  have he := join_runs hj h.closes ho (two_runs hj hz (zero_run (r := r)))
  exact ⟨j+1,recover_ray h (read_angle (by omega : 0 < p) he)⟩

theorem first_lands (hp : 1 < p) :
    exactDirection p (firstDirection p) ∧
      landsAt (cardioidParam (primaryMultiplier p)) (firstDirection p) (primaryMultiplier p / 2) := by
  have hp' : 0 < p := by omega
  have hb := primitive_primary hp
  obtain ⟨hc,hx,_,v,hv,hl⟩ := primitive_witness hp' hb
  obtain ⟨i,hi⟩ := contains_first hp (primary_phases hp' hb rfl hv.1 hl)
  have he := iterated_direction hv.1 i
  have hk := (end_iterate (g := seriesAt (cardioidParam (primaryMultiplier p))) (u := v) hc hx ⟨chosen_chart hc,hv.1.1,hl⟩ i).landing
  rw [hi] at he hk
  exact ⟨exact_at_primitive hc hp' hb hx (cardioid_fixed _).2 he hk,hk⟩

end LeanLibrary.UnitFractionOrbit
