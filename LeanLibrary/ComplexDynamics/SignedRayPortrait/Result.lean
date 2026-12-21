module

public import LeanLibrary.ComplexDynamics.SignedRayPortrait.NegatePhase
public import LeanLibrary.ComplexDynamics.SignedRayPortrait.NegativeRay
public import LeanLibrary.ComplexDynamics.SignedRayPortrait.NegativeOrder
public import LeanLibrary.ComplexDynamics.SignedRayPortrait.NegativeWitness
public import LeanLibrary.ComplexDynamics.SignedRayPortrait.Transport
public import LeanLibrary.ComplexDynamics.SignedRayPortrait.Exhaustion
public import LeanLibrary.ComplexDynamics.SignedRayPortrait.ExactInterval

public section
noncomputable section

namespace LeanLibrary.SignedRayPortrait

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
open LeanLibrary.UnitFractionOrbit

variable {p : ℕ}

theorem positive_portrait (hp : 1 < p) :
    signedPortrait (primaryMultiplier p) p (firstAngle p) :=
  signed_exhaustion (by omega : 0 < p) (primitive_primary hp) (first_lands hp)

theorem negative_portrait (hp : 1 < p) :
    signedPortrait (internalRotation (-(1/(p:ℝ)))) p (-firstAngle p) := by
  have hb := negative_order hp
  obtain ⟨r,u,h,hu,hl⟩ := negative_witness hp hb rfl
  have he := negative_first hp (negate_phase h)
  exact signed_exhaustion (by omega : 0 < p) hb
    (transport_witness (by omega : 0 < p) hb hu.1 hl he)

theorem signed_primary (hp : 1 < p) :
    signedPortrait (internalRotation (1/(p:ℝ))) p (firstAngle p) ∧
    signedPortrait (internalRotation (-(1/(p:ℝ)))) p (-firstAngle p) :=
  ⟨positive_portrait hp,negative_portrait hp⟩

end LeanLibrary.SignedRayPortrait
