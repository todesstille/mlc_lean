module

public import LeanLibrary.ComplexDynamics.RayBudget.Defs

public section

namespace LeanLibrary.RayBudget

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
open LeanLibrary.CenterPolynomial
open LeanLibrary.CenterRootBijection
open LeanLibrary.WindowLogarithm
open LeanLibrary.LogSeparation
open LeanLibrary.ClosedParameters LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.PairComplement
open LeanLibrary.LocalSlit
open LeanLibrary.SlitRatio
open LeanLibrary.SlitConnectivity
open LeanLibrary.MandelbrotUniformization LeanLibrary.CriticalCoordinate
open LeanLibrary.PeriodicSeparation
open LeanLibrary.RegularPathGap
open LeanLibrary.FarParameter LeanLibrary.FarAsymptotic LeanLibrary.FarTipLimit LeanLibrary.FreePeriodicReturn LeanLibrary.FreeComponents
open LeanLibrary.TransverseAngles
open LeanLibrary.LateralSigns
open LeanLibrary.LateralJump
open LeanLibrary.UnremovableSlit
open LeanLibrary.UniqueOrbitCut
open LeanLibrary.FreePortrait
open LeanLibrary.SlitBranchIdentity
open LeanLibrary.SingularSlitLimit
open LeanLibrary.BoundaryExtension LeanLibrary.SatelliteAttachment LeanLibrary.GapComponent
open LeanLibrary.SatelliteCapture
open LeanLibrary.SatelliteParameterRays
open LeanLibrary.PrimitiveAccessPair
open LeanLibrary.CanonicalFixedMarks LeanLibrary.DividingFixedPoint
open LeanLibrary.ParameterFibers

theorem saturated_budget {R : Finset ℂ} {a : ℂ} {f : ℂ → ℕ} (ha : a ∈ R)
    (he : f a = 1) (hs : (∑ r ∈ R, f r) + 1 = 2*R.card)
    (hl : ∀ r ∈ R, r ≠ a → 2 ≤ f r) :
    ∀ r ∈ R, r ≠ a → f r = 2 := by
  -- BEGIN PROOF
  classical
  have hsum := Finset.add_sum_erase R f ha
  have hcard := Finset.card_erase_of_mem ha
  have hpos : 0 < R.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hbudget : (∑ x ∈ R.erase a, f x) = 2 * (R.erase a).card := by omega
  intro r hr hn
  by_contra heq
  have hlt : 2 < f r := lt_of_le_of_ne (hl r hr hn) (Ne.symm heq)
  have hstrict : (∑ x ∈ R.erase a, (2 : ℕ)) < ∑ x ∈ R.erase a, f x :=
    Finset.sum_lt_sum (fun x hx => hl x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1)
      ⟨r, Finset.mem_erase.mpr ⟨hn, hr⟩, hlt⟩
  have hconst : (∑ x ∈ R.erase a, (2 : ℕ)) = 2 * (R.erase a).card := by
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm 2]
  exact (hconst.trans hbudget.symm).not_lt hstrict
  -- END PROOF

end LeanLibrary.RayBudget
