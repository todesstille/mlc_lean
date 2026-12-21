module

public import LeanLibrary.ComplexDynamics.PrimaryLimbPortrait.Defs

public section

namespace LeanLibrary.PrimaryLimbPortrait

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

theorem closure_limb {H : Set ℂ} {c : ℂ} (hc : c ∈ closure H) (ho : H ⊆ beyondCardioid)
    (hs : IsPreconnected H) (hn : H.Nonempty) (he : c ∈ beyondCardioid) :
    c ∈ limbThrough H := by
  -- BEGIN PROOF
  have hi : H ⊆ insert c H := subset_insert c H
  have hclosed : insert c H ⊆ closure H := insert_subset_iff.mpr ⟨hc, subset_closure⟩
  obtain ⟨a, ha⟩ := hn
  exact ⟨insert c H, hs.subset_closure hi hclosed, insert_subset_iff.mpr ⟨he, ho⟩,
    ⟨a, hi ha, ha⟩, mem_insert c H⟩
  -- END PROOF

end LeanLibrary.PrimaryLimbPortrait
