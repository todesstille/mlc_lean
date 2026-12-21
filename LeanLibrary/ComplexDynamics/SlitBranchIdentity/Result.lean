module

public import LeanLibrary.ComplexDynamics.SlitBranchIdentity.Same
public import LeanLibrary.ComplexDynamics.SlitBranchIdentity.Simple
public import LeanLibrary.ComplexDynamics.SlitBranchIdentity.Sequence
public import LeanLibrary.ComplexDynamics.SlitBranchIdentity.Germ
public import LeanLibrary.ComplexDynamics.SlitBranchIdentity.Propagate
public import LeanLibrary.ComplexDynamics.SlitBranchIdentity.Restrict

public section
noncomputable section

namespace LeanLibrary.SlitBranchIdentity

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

theorem short_mark_extends {A : Set ℂ} {v r x : ℂ} {n k : ℕ} {a : ℕ → ℂ}
    (h : LoneCut A (v^2) r) (hv : v ∈ A) (hn : 0 < n) (hp : periodicDirection n v)
    (hd : k ∣ n) (ha : Tendsto a atTop (𝓝 r)) (hs : ∀ i, a i ∈ freeParameters A)
    (hx : Tendsto (fun i => freeTip (a i) v) atTop (𝓝 x))
    (hk : ∀ i, IsPeriodicPt (quadraticMap (a i)) k (freeTip (a i) v))
    (hr : deriv ((quadraticMap r)^[k]) x ≠ 1) : TipExtension A v r := by
  obtain ⟨f,hm⟩ := fixed_mark (periodic_limit ha hx hk) hr
  obtain ⟨U,hu,hf,hu'⟩ := mark_nearby hm hd
  obtain ⟨ε,hε,hq⟩ := local_free_piece h hu
  obtain ⟨i,hi,he⟩ := ((ha.eventually (ball_mem_nhds r hε)).and (mark_on_sequence hm ha hx hk)).exists
  have hw : a i ∈ smallFree A r ε := ⟨hi,hs i⟩
  obtain ⟨V,ht,hi',hj⟩ := hq ⟨a i,hw⟩
  have hc := (hi' (hj hw)).1
  have hg := germ_on_sequence h.cuts hv (hs i) hn hp (hf _ hc) he (hu' _ hc)
    (fun _ => agree_near_mark)
  exact extension_of_agreement hu hf hε hj (same_on_piece h.cuts hv hf ht hi' (hj hw) hg)

end LeanLibrary.SlitBranchIdentity
