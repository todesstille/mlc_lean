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

theorem regular_apart {c u : ℂ} {n : ℕ} (hc : c ∈ beyondCardioid) (hn : 0 < n)
    (hu : periodicDirection n u) (he : ¬ exceptional n c) (ha : ¬ fixedPair c u) :
    ∀ᶠ d in 𝓝[beyondCardioid] c, ¬ fixedPair d u := by
  -- BEGIN PROOF
  have hsub : beyondCardioid ⊆ mandelbrotSet := diff_subset
  exact (apart_near ⟨hc.1, he⟩ hn hu (square_period hu) ha).filter_mono (nhdsWithin_mono c hsub)
  -- END PROOF

end LeanLibrary.FixedPairClopen
