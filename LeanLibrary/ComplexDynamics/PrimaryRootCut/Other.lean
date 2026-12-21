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

theorem region_complement {U S : Set ℂ} {b c : ℂ} (ht : closure U ⊆ insert b U)
    (hs : b ∉ S) (hc : c ∈ S) (hn : c ∉ U) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, d ∉ U := by
  -- BEGIN PROOF
  have hnot : c ∉ closure U := by
    intro hcl
    rcases mem_insert_iff.mp (ht hcl) with hcb | hu
    · exact hs (hcb ▸ hc)
    · exact hn hu
  have he : ∀ᶠ d in 𝓝 c, d ∉ closure U := isClosed_closure.isOpen_compl.mem_nhds hnot
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ hd hU => hd (subset_closure hU)
  -- END PROOF

end LeanLibrary.PrimaryRootCut
