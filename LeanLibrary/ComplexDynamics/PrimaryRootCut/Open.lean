module

public import LeanLibrary.ComplexDynamics.PrimaryRootCut.Defs

public section

namespace LeanLibrary.PrimaryRootCut

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalEscape LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.CanonicalRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ConstantPortrait
open LeanLibrary.DividingFixedPoint LeanLibrary.RootRaySpecialization LeanLibrary.CardioidPortrait
open LeanLibrary.PrimaryRayPeriod LeanLibrary.FixedRayCycle LeanLibrary.FullPrimaryPortrait
open LeanLibrary.ChildRayPortrait LeanLibrary.MarkedRayTransport LeanLibrary.ParabolicLanding
open LeanLibrary.FixedPointAccess LeanLibrary.AnalyticLanding LeanLibrary.PeriodicDirections
open LeanLibrary.FixedPairUniqueness
open LeanLibrary.FixedPairClopen
open LeanLibrary.PrimaryComponent LeanLibrary.UnitFractionOrbit LeanLibrary.SignedRayPortrait LeanLibrary.LiftedPortrait
open LeanLibrary.SatelliteAttachment LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension
open LeanLibrary.PrimaryLimbPortrait
open LeanLibrary.ParabolicAccess LeanLibrary.PeriodicLanding
open LeanLibrary.CanonicalFixedMarks
open LeanLibrary.MarkedPrimaryLimb
open LeanLibrary.SemicircleLift LeanLibrary.ParabolicAngleSum LeanLibrary.ClosedRay LeanLibrary.PrimaryPortrait
open LeanLibrary.RootFromRay
open LeanLibrary.LimbPinching

theorem region_open_in {u c : ℂ} {p : ℕ} (hp : 0 < p) (hu : periodicDirection p u) (hc : c ∈ pairRegion u) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, d ∈ pairRegion u := by
  -- BEGIN PROOF
  have hout : ∀ᶠ d in 𝓝[mandelbrotSet] c, d ∈ (closure mainCardioid)ᶜ :=
    mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hc.1.2)
  filter_upwards [pair_stable hc.1 hp hu hc.2, self_mem_nhdsWithin, hout] with d hd hm hn
  exact ⟨⟨hm, hn⟩, hd⟩
  -- END PROOF

end LeanLibrary.PrimaryRootCut
