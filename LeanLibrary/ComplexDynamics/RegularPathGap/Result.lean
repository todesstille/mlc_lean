module

public import LeanLibrary.ComplexDynamics.RegularPathGap.Closed
public import LeanLibrary.ComplexDynamics.RegularPathGap.Select
public import LeanLibrary.ComplexDynamics.RegularPathGap.Gap
public import LeanLibrary.ComplexDynamics.RegularPathGap.Intermediate
public import LeanLibrary.ComplexDynamics.RegularPathGap.Tends
public import LeanLibrary.ComplexDynamics.RegularPathGap.Ray

public section
noncomputable section

namespace LeanLibrary.RegularPathGap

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

variable {I : Set ℝ} {γ : ℝ → ℂ} {p : ℕ} {P Q X Y : ℕ → ℝ → ℂ}

theorem avoid_along (hp : 0 < p) (hi : IsCompact I)
    (hx : PeriodPath p γ I P X) (hy : PeriodPath p γ I Q Y)
    {ε : ℝ} (he : forbiddenDistance p (γ '' I) ε) :
    ∀ᶠ i in atTop, ∀ t ∈ I, dist (X i t) (Y i t) ≠ ε := by
  by_contra hn
  obtain ⟨s,t,t₀,hs,ht,hl,hm,hd⟩ :=
    frequent_equal (f := fun i r => dist (X i r) (Y i r)) hi hn
  exact forbidden_limit (x := fun i => X (s i) (t i)) (y := fun i => Y (s i) (t i))
    hp (show γ t₀ ∈ γ '' I from ⟨t₀,ht,rfl⟩) he (hx.follows s hs t t₀ ht hl) (hy.follows s hs t t₀ ht hl)
    (fun i => hx.periodic _ _ (hm i)) (fun i => hy.periodic _ _ (hm i)) hd

theorem transfer_along (hp : 0 < p) (hi : IsCompact I) (hk : IsPreconnected I)
    (hr : regularCompact p (γ '' I)) (hx : PeriodPath p γ I P X)
    (hy : PeriodPath p γ I Q Y) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hl : Tendsto (fun i => dist (X i a) (Y i a)) atTop (𝓝 0)) :
    Tendsto (fun i => dist (X i b) (Y i b)) atTop (𝓝 0) := by
  refine distance_vanish (x := fun i => X i b) (y := fun i => Y i b) ?_
  intro η hη
  obtain ⟨ε,hε,he,hf⟩ := choose_forbidden hp hr hη
  refine ⟨ε,he,?_⟩
  filter_upwards [avoid_along hp hi hx hy hf,hl.eventually (gt_mem_nhds hε)] with i hv hs
  exact distance_transfer hk ha hb (hx.continuous i) (hy.continuous i) hs hv

end LeanLibrary.RegularPathGap
