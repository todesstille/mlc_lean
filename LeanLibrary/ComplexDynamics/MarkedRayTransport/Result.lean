module

public import LeanLibrary.ComplexDynamics.MarkedRayTransport.Choose
public import LeanLibrary.ComplexDynamics.MarkedRayTransport.Move
public import LeanLibrary.ComplexDynamics.MarkedRayTransport.Initial
public import LeanLibrary.ComplexDynamics.MarkedRayTransport.OneStep
public import LeanLibrary.ComplexDynamics.MarkedRayTransport.RegularPair
public import LeanLibrary.ComplexDynamics.MarkedRayTransport.RootCopy
public import LeanLibrary.ComplexDynamics.MarkedRayTransport.PeriodMark

public section
noncomputable section

namespace LeanLibrary.MarkedRayTransport

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar
open LeanLibrary.UniformRayBand
open LeanLibrary.RayTailContraction
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ClosedRay
open LeanLibrary.SeparatedLanding
open LeanLibrary.QuadraticRigidity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential
open LeanLibrary.BoundaryParametrization
open LeanLibrary.ExternalEscape LeanLibrary.FixedRayCycle
open LeanLibrary.CompactAccess
open LeanLibrary.PrimaryPortrait
open LeanLibrary.PeriodicFiber
open LeanLibrary.FullPrimaryPortrait LeanLibrary.SemicircleLift LeanLibrary.RayExceptions LeanLibrary.PrimaryRayPeriod
open LeanLibrary.FixedPointAccess
open LeanLibrary.HyperbolicComponents LeanLibrary.CanonicalRays
open LeanLibrary.RayPersistence
open LeanLibrary.HyperbolicLanding
open LeanLibrary.ClosedComponents LeanLibrary.HyperbolicBoundary LeanLibrary.ConstantPortrait
open LeanLibrary.DividingFixedPoint
open LeanLibrary.CardioidPortrait LeanLibrary.PeriodicLanding LeanLibrary.PeriodicDirections LeanLibrary.ParabolicAccess
open LeanLibrary.RootRaySpecialization
open LeanLibrary.SignedRayPortrait LeanLibrary.UnitFractionOrbit LeanLibrary.LiftedPortrait
open LeanLibrary.ChildRayPortrait
open LeanLibrary.BoundaryExtension LeanLibrary.SatelliteAttachment
open LeanLibrary.PrimaryComponent
open LeanLibrary.FiniteExceptions LeanLibrary.AnalyticLanding

variable {S : Set ℂ} {p : ℕ} {b c d x u : ℂ}

theorem matches_of_regular_pair (hc : c ∈ rayRegular p) (hp : 0 < p) (hb : IsPrimitiveRoot b p)
    (hu : periodicDirection p u) (hk : u ∈ fixedAccess (cardioidParam b) (b/2))
    (ht : fixedPair c u) : ∃! y, MatchesRoot b c y := by
  obtain ⟨y,hl,hy,hr⟩ := regular_pair_point hc hp hu ht
  have hh := root_from_pair hc.1 (primitive_norm hp hb) hp hu hk hl hy (repelling_one_step hy hr)
  exact ⟨y,hh,fun _ hz => matches_unique hz hh ⟨u,hk⟩⟩

theorem transport_root (hs : IsPreconnected S) (hi : S ⊆ rayRegular p) (hc : c ∈ S)
    (hd : d ∈ S) (hp : 0 < p) (hb : IsPrimitiveRoot b p) (hx : MatchesRoot b c x) :
    ∃! y, MatchesRoot b d y := by
  obtain ⟨v,hv,hk⟩ := root_access_witness hp hb
  exact matches_of_regular_pair (hi hd) hp hb hv.1 hk
    (move_pair hs hi hc hd hp hv.1 (initial_pair (hi hc).1 hx hk))

theorem transport_except_finite (hp : 0 < p) (hb : IsPrimitiveRoot b p) :
    (exceptionSet p).Finite ∧ ∀ T ⊆ mandelbrotSet \ exceptionSet p, IsPreconnected T →
      ∀ a ∈ T, ∀ z, MatchesRoot b a z → ∀ e ∈ T, ∃! y, MatchesRoot b e y := by
  refine ⟨finite_exceptions hp,?_⟩
  intro T ht hs a ha z hz e he
  exact transport_root hs ht ha he hp hb hz

end LeanLibrary.MarkedRayTransport
