module

public import LeanLibrary.ComplexDynamics.LocalSlit.Continuous
public import LeanLibrary.ComplexDynamics.LocalSlit.Height
public import LeanLibrary.ComplexDynamics.LocalSlit.Short
public import LeanLibrary.ComplexDynamics.LocalSlit.Arc
public import LeanLibrary.ComplexDynamics.LocalSlit.Closed
public import LeanLibrary.ComplexDynamics.LocalSlit.Meeting
public import LeanLibrary.ComplexDynamics.LocalSlit.Cover

public section
noncomputable section

namespace LeanLibrary.LocalSlit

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

theorem local_ray_cut {u r : ℂ} {R : ℝ}
    (hu : ‖u‖ = 1) (hl : ParameterLands u r) (hr : 0 < R) :
    ∃ T F, LocalCut (closedTrace u r) r R (endCurve u r) T F := by
  have hc := end_curve_continuous hu hl
  have he : endCurve u r 0 = r := by simp [endCurve]
  obtain ⟨T,ht,hi⟩ := end_curve_short hr hc he
  have hh : ∀ t ∈ Icc 0 T, parameterHeight (endCurve u r t) = t :=
    fun _ hz => end_curve_height hu hl hz.1
  have hz : parameterHeight r = 0 := by simpa [he] using end_curve_height hu hl (le_refl (0:ℝ))
  obtain ⟨hf,hn⟩ := wall_closed (trace_closed hu hl) hr ht hz
  have hT : T ∈ Icc 0 T := ⟨ht.le,le_rfl⟩
  have hend : endCurve u r T ∈ farWall (closedTrace u r) r R T :=
    Or.inl ⟨end_curve_arc u r T ⟨T,hT,rfl⟩, (hh T hT).ge⟩
  exact ⟨T,_,ht,hc.mono (fun _ hw => hw.1),end_curve_arc u r T,hh,hf,hn,hend,
    wall_meeting hi hh,wall_covers hu ht⟩

end LeanLibrary.LocalSlit
