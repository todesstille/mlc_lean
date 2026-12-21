module

public import LeanLibrary.ComplexDynamics.PeriodicSeparation.Bound
public import LeanLibrary.ComplexDynamics.PeriodicSeparation.Closed
public import LeanLibrary.ComplexDynamics.PeriodicSeparation.Extract
public import LeanLibrary.ComplexDynamics.PeriodicSeparation.Local
public import LeanLibrary.ComplexDynamics.PeriodicSeparation.Compact
public import LeanLibrary.ComplexDynamics.PeriodicSeparation.Counter
public import LeanLibrary.ComplexDynamics.PeriodicSeparation.Paired

public section
noncomputable section

namespace LeanLibrary.PeriodicSeparation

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

variable {p : ℕ} {S : Set ℂ}

theorem extract_return {c : ℂ} {a z : ℕ → ℂ} (hp : 0 < p) (ha : Tendsto a atTop (𝓝 c))
    (hf : ∀ i, IsPeriodicPt (quadraticMap (a i)) p (z i)) :
    ∃ (x : ℂ) (s : ℕ → ℕ), IsPeriodicPt (quadraticMap c) p x ∧ StrictMono s ∧
      Tendsto (z ∘ s) atTop (𝓝 x) := by
  obtain ⟨x,s,hs,hx⟩ := periodic_subsequence ha (fun i => periodic_size hp (hf i)) hf
  exact ⟨x,s,periodic_limit (ha.comp hs.tendsto_atTop) hx (fun i => hf (s i)),hs,hx⟩

theorem uniform_separation (hp : 0 < p) (h : regularCompact p S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ S, ∀ x y, IsPeriodicPt (quadraticMap c) p x →
      IsPeriodicPt (quadraticMap c) p y → x ≠ y → δ ≤ dist x y := by
  by_contra hn
  obtain ⟨a,z,w,ha,hz,hw,he,hd⟩ := close_periodic_pairs hn
  obtain ⟨c,hc,s,hs,hl⟩ := h.1.tendsto_subseq ha
  obtain ⟨x,t,hx,ht,hz'⟩ := extract_return hp hl (z := z ∘ s) (fun i => hz (s i))
  have hm := (hs.comp ht).tendsto_atTop
  have hw' : Tendsto (w ∘ (s ∘ t)) atTop (𝓝 x) :=
    paired_limit hz' (hd.comp hm)
  obtain ⟨i,hi⟩ := (regular_local (hl.comp ht.tendsto_atTop) hz' hw' hx (h.2 _ hc _ hx)
    (fun i => hz (s (t i))) (fun i => hw (s (t i)))).exists
  exact he _ hi

end LeanLibrary.PeriodicSeparation
