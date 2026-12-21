module

public import LeanLibrary.ComplexDynamics.FixedPairClopen.Defs

public section

namespace LeanLibrary.FixedPairClopen

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalEscape LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.CanonicalRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ConstantPortrait
open LeanLibrary.DividingFixedPoint LeanLibrary.RootRaySpecialization LeanLibrary.CardioidPortrait
open LeanLibrary.PrimaryRayPeriod LeanLibrary.FixedRayCycle LeanLibrary.FullPrimaryPortrait
open LeanLibrary.ChildRayPortrait LeanLibrary.MarkedRayTransport LeanLibrary.ParabolicLanding
open LeanLibrary.FixedPointAccess LeanLibrary.AnalyticLanding LeanLibrary.PeriodicDirections
open LeanLibrary.FixedPairUniqueness

theorem local_equivalence {P : ℂ → Prop} {S : Set ℂ} (hs : S ⊆ beyondCardioid) {c : ℂ}
    (ho : P c → ∀ᶠ d in 𝓝[mandelbrotSet] c, P d)
    (ha : ¬ P c → ∀ᶠ d in 𝓝[beyondCardioid] c, ¬ P d) :
    ∀ᶠ d in 𝓝[S] c, P c ↔ P d := by
  -- BEGIN PROOF
  by_cases hp : P c
  · have hm : S ⊆ mandelbrotSet := fun _ h => (hs h).1
    exact ((ho hp).filter_mono (nhdsWithin_mono c hm)).mono fun _ hd =>
      ⟨fun _ => hd, fun _ => hp⟩
  · exact ((ha hp).filter_mono (nhdsWithin_mono c hs)).mono fun _ hd =>
      ⟨fun h => (hp h).elim, fun h => (hd h).elim⟩
  -- END PROOF

end LeanLibrary.FixedPairClopen
