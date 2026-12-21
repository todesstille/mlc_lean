module

public import LeanLibrary.ComplexDynamics.PrimaryLimbComponent.Defs

public section

namespace LeanLibrary.PrimaryLimbComponent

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
open LeanLibrary.PrimaryRootCut

theorem limb_closure {H : Set ℂ} {p : ℕ} {b : ℂ} (hp : 1 < p) (hb : IsPrimitiveRoot b p)
    (h : fullPortrait b p H) (hs : IsConnected (limbThrough H)) :
    closure (limbThrough H) = attachedSide b H := by
  -- BEGIN PROOF
  have hout : limbThrough H ⊆ beyondCardioid := by
    rintro z ⟨S, _, hS, _, hz⟩
    exact hS hz
  have hM : closure (limbThrough H) ⊆ mandelbrotSet :=
    closure_minimal (fun _ hz => (hout hz).1) isClosed_mandelbrotSet
  have hpinch := limb_pinches hp hb h
  have hroot : cardioidParam b ∈ closure (limbThrough H) ∩ closure mainCardioid := by
    rw [hpinch]
    exact mem_singleton _
  apply Set.Subset.antisymm
  · intro c hc
    by_cases hcard : c ∈ closure mainCardioid
    · have he : c ∈ closure (limbThrough H) ∩ closure mainCardioid := ⟨hc, hcard⟩
      rw [hpinch] at he
      exact mem_insert_iff.mpr (Or.inl (mem_singleton_iff.mp he))
    · have hS : IsPreconnected (insert c (limbThrough H)) :=
        hs.2.subset_closure (subset_insert _ _) (insert_subset_iff.mpr ⟨hc, subset_closure⟩)
      have hSM : insert c (limbThrough H) ⊆ mandelbrotSet :=
        insert_subset_iff.mpr ⟨hM hc, subset_closure.trans hM⟩
      obtain ⟨z, hz⟩ := h.2.1
      have hmeet : (insert c (limbThrough H) ∩ H).Nonempty :=
        ⟨z, mem_insert_of_mem _ (component_in_limb hp h hz), hz⟩
      have hnot : cardioidParam b ∉ insert c (limbThrough H) := by
        intro hr
        rcases mem_insert_iff.mp hr with hr | hr
        · exact hcard (hr ▸ hroot.2)
        · exact (hout hr).2 hroot.2
      exact mem_insert_of_mem _ (connected_limb hp hb h hS hSM hmeet hnot (mem_insert _ _))
  · exact insert_subset_iff.mpr ⟨hroot.1, subset_closure⟩
  -- END PROOF

end LeanLibrary.PrimaryLimbComponent
