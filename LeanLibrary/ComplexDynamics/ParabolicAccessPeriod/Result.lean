module

public import LeanLibrary.ComplexDynamics.ParabolicAccessPeriod.Domain
public import LeanLibrary.ComplexDynamics.ParabolicAccessPeriod.Unit
public import LeanLibrary.ComplexDynamics.ParabolicAccessPeriod.Trace
public import LeanLibrary.ComplexDynamics.ParabolicAccessPeriod.Count
public import LeanLibrary.ComplexDynamics.ParabolicAccessPeriod.Slit
public import LeanLibrary.ComplexDynamics.ParabolicAccessPeriod.Shift
public import LeanLibrary.ComplexDynamics.ParabolicAccessPeriod.Compare

public section
noncomputable section

namespace LeanLibrary.ParabolicAccessPeriod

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

variable {n k : ℕ} {c x u : ℂ}

theorem parabolic_all_angles (h : Parabolic n c) (hf : UnitTime c x k) :
    (allAccess (seriesAt c) x).Nonempty ∧
    (allAccess (seriesAt c) x).Finite ∧
    (allAccess (seriesAt c) x).ncard ≤ 2^n-1 ∧
    ∀ u ∈ allAccess (seriesAt c) x, exactDirection n u := by
  have hc := parabolic_in_set h
  obtain ⟨ht,hz⟩ := parabolic_landing_data hc hf
  have ha : ∀ u ∈ allAccess (seriesAt c) x, exactDirection n u := by
    intro w hw
    obtain ⟨j,hj,hv⟩ := all_periodic_accesses ht hc hz hf.1 hf.2.1 hw
    exact formal_ray_period hc h hf hj hv hw.2
  obtain ⟨hs,hd⟩ := finite_fiber (parabolic_positive h) ha
  exact ⟨access_nonempty ht (unit_point_boundary hf),hs,hd,ha⟩

theorem formal_parameter_ray (h : Parabolic n c) :
    ∃ u, exactDirection n u ∧ ParameterLands u c := by
  obtain ⟨x,hx⟩ := unit_witness h
  obtain ⟨⟨u,hu⟩,_,_,ha⟩ := parabolic_all_angles h hx
  obtain ⟨i,hi,hl⟩ := neutral_forces_cut (parabolic_in_set h) hx (ha _ hu) hu.2
  exact ⟨_,exact_under_shift hx.1 (ha _ hu) hi,hl⟩

theorem parameter_ray_formal (hn : 0 < n) (hu : exactDirection n u) (hl : ParameterLands u c) :
    Parabolic n c := by
  obtain ⟨_,⟨x,hx,hf⟩,k,_,_,hk,_⟩ := landing_parabolic hn hu.1 hl
  have he := hk.2.2
  have ha := (parabolic_all_angles he hf).2.2.2 u ⟨hu.1.1,hx⟩
  exact (exact_order_unique hn (parabolic_positive he) hu ha).symm ▸ he

end LeanLibrary.ParabolicAccessPeriod
