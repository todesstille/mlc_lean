module

public import LeanLibrary.ComplexDynamics.ParabolicRayPeriod.Scale
public import LeanLibrary.ComplexDynamics.ParabolicRayPeriod.Direction
public import LeanLibrary.ComplexDynamics.ParabolicRayPeriod.Real
public import LeanLibrary.ComplexDynamics.ParabolicRayPeriod.Neutral
public import LeanLibrary.ComplexDynamics.ParabolicRayPeriod.Least
public import LeanLibrary.ComplexDynamics.ParabolicRayPeriod.RootTime

public section
noncomputable section

namespace LeanLibrary.ParabolicRayPeriod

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

variable {n k : ℕ} {c x u : ℂ}

theorem parabolic_return_direction (hc : c ∈ mandelbrotSet) (hf : UnitTime c x n)
    (hk : 0 < k) (hu : periodicDirection k u) (hl : landsAt c u x) :
    periodicDirection n u := by
  have he : RayEnd c (seriesAt c) u x := ⟨chosen_chart hc,hu.1,hl⟩
  have hz := orbit_turn_zero he hc (repeat_direction (n := n) hu) (unit_multiple hf hk)
  have ht := turn_zero (cycle_law he hc hf) hk hz
  have hi := (block_im (seriesAt c) c x u 0 n).trans ht
  have hd := zero_phase_exp (power_direction_norm hu.1 0) (power_direction_norm hu.1 (0+n))
    (block_unit he hc hf 0) hi
  exact ⟨hu.1,by simpa [squareIter] using hd⟩

theorem formal_ray_period (hc : c ∈ mandelbrotSet) (h : Parabolic n c)
    (hf : UnitTime c x k) {j : ℕ} (hj : 0 < j) (hu : periodicDirection j u)
    (hl : landsAt c u x) : exactDirection n u := by
  have hr := return_at_formal h hf
  apply ray_least (x := x) h (parabolic_return_direction hc hr hj hu hl)
  intro i hi hv
  exact unit_of_neutral hc hi hv hl (neutral_returns hr hi (periodic_end hc hv.1 hv.2 hl))

end LeanLibrary.ParabolicRayPeriod
