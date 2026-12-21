module

public import LeanLibrary.ComplexDynamics.SingularSlitLimit.Select
public import LeanLibrary.ComplexDynamics.SingularSlitLimit.Limits
public import LeanLibrary.ComplexDynamics.SingularSlitLimit.Order
public import LeanLibrary.ComplexDynamics.SingularSlitLimit.Exact
public import LeanLibrary.ComplexDynamics.SingularSlitLimit.Break
public import LeanLibrary.ComplexDynamics.SingularSlitLimit.Free

public section
noncomputable section

namespace LeanLibrary.SingularSlitLimit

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

theorem singular_subsequence {A : Set ℂ} {n : ℕ} {v r : ℂ} {a : ℕ → ℂ}
    (h : LoneCut A (v^2) r) (hr : Parabolic n r) (hv : v ∈ A) (hp : periodicDirection n v)
    (ha : Tendsto a atTop (𝓝 r)) (hs : ∀ i, a i ∈ freeParameters A) :
    ∃ (s : ℕ → ℕ) (x : ℂ), StrictMono s ∧ SingularLimit n r v (a ∘ s) x := by
  have hn := parabolic_positive hr
  obtain ⟨t,x,ht,hx⟩ := free_subsequence h.cuts hv hn hp ha hs
  obtain ⟨s,k,hsi,hk,hd,he⟩ := period_subsequence (a := a ∘ t)
    (z := fun i => freeTip (a (t i)) v) hn (fun i => free_periodic h.cuts hv (hs (t i)) hp.2)
  have hc := ha.comp (ht.comp hsi).tendsto_atTop
  have hl := hx.comp hsi.tendsto_atTop
  have hf := singular_only h hv hn hp hk hd hc (fun i => hs (t (s i))) hl (minimal_returns (a := a ∘ (t ∘ s)) (z := fun i => freeTip (a (t (s i))) v) he)
  have heq := order_of_limit hr hf hd
  subst k
  exact ⟨t ∘ s,x,ht.comp hsi,hf,he,hl,limit_multiplier hc hl hf⟩

end LeanLibrary.SingularSlitLimit
