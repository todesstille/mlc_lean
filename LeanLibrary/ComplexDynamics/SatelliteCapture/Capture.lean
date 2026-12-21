module

public import LeanLibrary.ComplexDynamics.SatelliteCapture.Defs

public section

namespace LeanLibrary.SatelliteCapture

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

theorem capture_along {r z v : ℂ} {n j : ℕ} {a : ℕ → ℂ} {F : ℂ → ℂ}
    (h : Branch n r z 1 F) (hn : 0 < n) (hh : ∀ i, a i ≠ r)
    (hm : ∀ i, minimalPeriod (quadraticMap (a i)) (freeTip (a i) v) = n)
    (ht : Tendsto (fun i => (a i,(quadraticMap (a i))^[j] (freeTip (a i) v))) atTop
      (𝓝 (r,z))) :
    ∀ᶠ i in atTop, F (value n (a i,freeTip (a i) v)) = a i := by
  -- BEGIN PROOF
  filter_upwards [ht.eventually h.captures] with i hi
  have hp := isPeriodicPt_minimalPeriod (quadraticMap (a i)) (freeTip (a i) v)
  rw [hm i] at hp
  have he := hi (hh i) ((cyclic_period hn hp j).trans (hm i))
  rwa [cyclic_value hp j] at he
  -- END PROOF

end LeanLibrary.SatelliteCapture
