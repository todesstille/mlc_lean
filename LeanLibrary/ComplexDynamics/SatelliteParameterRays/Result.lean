module

public import LeanLibrary.ComplexDynamics.SatelliteParameterRays.Approach
public import LeanLibrary.ComplexDynamics.SatelliteParameterRays.Free
public import LeanLibrary.ComplexDynamics.SatelliteParameterRays.Sequence
public import LeanLibrary.ComplexDynamics.SatelliteParameterRays.Previous
public import LeanLibrary.ComplexDynamics.SatelliteParameterRays.Cut
public import LeanLibrary.ComplexDynamics.SatelliteParameterRays.Other

public section
noncomputable section

namespace LeanLibrary.SatelliteParameterRays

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

variable {A : Set ℂ} {r z v u : ℂ} {n : ℕ}

theorem satellite_not_lone (h : SatelliteMark n r z) (hv : v ∈ A)
    (hp : ∀ w ∈ A, periodicDirection n w) : ¬ LoneCut A (v^2) r := by
  intro hc
  obtain ⟨hr,hz,hm⟩ := satellite_data h
  obtain ⟨F,U,hF,hu,hi⟩ := simple_satellite_chart h hm
  obtain ⟨l,hl,hs⟩ := interior_approach hz.1 hF
  have ha := parameter_sequence hF.analytic hF.base hl
  have hw := fun i => child_free hr hc.cuts hp (hs i).2
  obtain ⟨s,x,ht,hx⟩ := singular_subsequence hc hr hv (hp _ hv) ha (fun i => (hw i).2)
  exact satellite_no_limit (v := v) hF hz hu hi (hl.comp ht.tendsto_atTop)
    (fun i => (hs (s i)).1) (fun i => (hw (s i)).1)
    (fun i => free_repelling hc.cuts hv (hw (s i)).2 hz.1 (hp _ hv).2) hx

theorem satellite_companion (h : SatelliteMark n r z) (hu : exactDirection n u)
    (hl : ParameterLands u r) :
    ∃ w ∈ angularOrbit n u, w ≠ u ∧ ParameterLands w r := by
  have hn := (satellite_data h).2.1.1
  obtain ⟨ha,hp⟩ := orbit_cut_data hn hu
  obtain ⟨v,hv,he⟩ := orbit_predecessor hn hu
  have hh := satellite_not_lone h hv (fun w hw => (hp w hw).1)
  have hk := other_landing ha (ha.system.2 hv) (show ParameterLands (v^2) r by rw [he]; exact hl) hh
  rw [he] at hk
  exact hk

theorem satellite_pair (h : SatelliteMark n r z) :
    ∃ u v, exactDirection n u ∧ exactDirection n v ∧ u ≠ v ∧
      ParameterLands u r ∧ ParameterLands v r ∧ v ∈ angularOrbit n u := by
  obtain ⟨hr,hz,_⟩ := satellite_data h
  obtain ⟨u,hu,hl⟩ := formal_parameter_ray hr
  obtain ⟨v,hv,hn,ht⟩ := satellite_companion h hu hl
  exact ⟨u,v,hu,(orbit_cut_data hz.1 hu).2 _ hv,hn.symm,hl,ht,hv⟩

end LeanLibrary.SatelliteParameterRays
