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

theorem cut_propagates {U S : Set ℂ} {b : ℂ} (hS : IsPreconnected S) (hi : S ⊆ mandelbrotSet)
    (hn : b ∉ S) (hm : (S ∩ U).Nonempty)
    (ho : ∀ c ∈ U, ∀ᶠ d in 𝓝[mandelbrotSet] c, d ∈ U)
    (ha : ∀ c ∈ S, c ∉ U → ∀ᶠ d in 𝓝[mandelbrotSet] c, d ∉ U) : S ⊆ U := by
  -- BEGIN PROOF
  have hl : ∀ c ∈ S, ∀ᶠ d in 𝓝[S] c, c ∈ U ↔ d ∈ U := by
    intro c hc
    exact predicate_local (P := fun z => z ∈ U) hi (ho c) (ha c hc)
  have hc := clopen_on_subtype (P := fun z => z ∈ U) (local_on_subtype hl)
  obtain ⟨c, hcS, hcU⟩ := hm
  intro d hd
  exact (constant_on_subtype hS hc hcS hd).mp hcU
  -- END PROOF

end LeanLibrary.PrimaryRootCut
