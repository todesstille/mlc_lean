module

public import LeanLibrary.ComplexDynamics.CenterPolynomial.Evaluate
public import LeanLibrary.ComplexDynamics.CenterPolynomial.Degree
public import LeanLibrary.ComplexDynamics.CenterPolynomial.Response
public import LeanLibrary.ComplexDynamics.CenterPolynomial.Reset
public import LeanLibrary.ComplexDynamics.CenterPolynomial.Multiple
public import LeanLibrary.ComplexDynamics.CenterPolynomial.Simple
public import LeanLibrary.ComplexDynamics.CenterPolynomial.Cardinality

public section
noncomputable section

namespace LeanLibrary.CenterPolynomial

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
open LeanLibrary.MovingRayTurn
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.OrbitTurnSum
open LeanLibrary.BlockRotation
open LeanLibrary.TurnSign
open LeanLibrary.ParabolicRayPeriod
open LeanLibrary.ParabolicCriticalOrbit LeanLibrary.ParabolicLanding LeanLibrary.JuliaExpansion
open LeanLibrary.BoundaryParametrization LeanLibrary.SeparatedLanding LeanLibrary.PeriodicFiber LeanLibrary.FixedPointAccess
open LeanLibrary.PeriodicPointAccess
open LeanLibrary.ItineraryCriterion LeanLibrary.FiniteRayCuts LeanLibrary.FreeLanding
open LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding LeanLibrary.FreeRepulsion LeanLibrary.ParabolicRayLimit
open LeanLibrary.ParabolicAccessPeriod
open LeanLibrary.PrimitiveParameter

theorem center_count {n : ℕ} (hn : 0 < n) :
    (returnCenters n).Finite ∧ (returnCenters n).ncard = 2^(n-1) := by
  have hd : (centerPolynomial n).natDegree = 2^(n-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa using center_degree k
  have hz : centerPolynomial n ≠ 0 := by
    intro he
    rw [he,Polynomial.natDegree_zero] at hd
    exact (by positivity : 0 < (2:ℕ)^(n-1)).ne hd
  have he : returnCenters n = {c : ℂ | (centerPolynomial n).eval c = 0} := by
    ext c
    simp only [returnCenters,mem_setOf_eq,center_eval]
  rw [he,← hd]
  apply simple_polynomial_card hz
  intro c hc
  rw [center_eval] at hc
  rw [center_variation (center_eval n)]
  exact center_simple hn hc (fun _ hp hdv hf =>
    response_at_multiple hp hn hdv hf (fun _ hm => response_reset hm hp))

end LeanLibrary.CenterPolynomial
