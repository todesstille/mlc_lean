module

public import LeanLibrary.ComplexDynamics.ParameterFibers.Grid
public import LeanLibrary.ComplexDynamics.ParameterFibers.Size
public import LeanLibrary.ComplexDynamics.ParameterFibers.Fiber
public import LeanLibrary.ComplexDynamics.ParameterFibers.Multiple
public import LeanLibrary.ComplexDynamics.ParameterFibers.Cusp
public import LeanLibrary.ComplexDynamics.ParameterFibers.One
public import LeanLibrary.ComplexDynamics.ParameterFibers.Trivial

public section
noncomputable section

namespace LeanLibrary.ParameterFibers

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

variable {n k : ℕ} {c u : ℂ}

theorem cusp_fiber (hn : 0 < n) :
    (1/4 : ℂ) ∈ rootGrid n ∧ gridFiber n (1/4) = {1} := by
  refine ⟨(mem_root_grid hn).mpr ⟨1,cusp_parabolic,one_dvd _⟩,?_⟩
  obtain ⟨w,hw,hl⟩ := formal_parameter_ray cusp_parabolic
  have he := unit_angle (by decide : 0 < 1) hw.1 hl cusp_parabolic
  subst w
  ext v
  rw [mem_grid_fiber hn,Finset.mem_singleton]
  exact ⟨fun h => unit_angle hn h.1 h.2 cusp_parabolic,
    by rintro rfl; exact ⟨periodic_multiple hw.1 (one_dvd _),hl⟩⟩

theorem fiber_exact (hn : 0 < n) (hr : Parabolic k c) (hd : k ∣ n) :
    u ∈ gridFiber n c ↔ exactDirection k u ∧ ParameterLands u c := by
  rw [mem_grid_fiber hn]
  refine ⟨fun h => ?_,fun h => ⟨periodic_multiple h.1.1 hd,h.2⟩⟩
  obtain ⟨_,⟨x,hl,hx⟩,_⟩ := landing_parabolic hn h.1 h.2
  exact ⟨(parabolic_all_angles hr hx).2.2.2 _ ⟨h.1.1,hl⟩,h.2⟩

end LeanLibrary.ParameterFibers
