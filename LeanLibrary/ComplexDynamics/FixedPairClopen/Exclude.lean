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

theorem other_pair_excludes {c u v : ℂ} {p : ℕ} (hc : c ∈ beyondCardioid)
    (hp : 0 < p) (hv : periodicDirection p v) (hn : v ≠ v^2) (ht : fixedPair c v)
    (hu : ‖u‖ = 1) (hm : u ≠ u^2) (ha : ¬ fixedPair c u)
    (hs : ∀ᶠ d in 𝓝[mandelbrotSet] c, fixedPair d v) :
    ∀ᶠ d in 𝓝[beyondCardioid] c, ¬ fixedPair d u := by
  -- BEGIN PROOF
  have hno : u ∉ angularOrbit p v := fun hmem =>
    ha ((pair_membership hc hp hv hn ht hu hm).mpr hmem)
  have hsub : beyondCardioid ⊆ mandelbrotSet := fun _ h => h.1
  have he := hs.filter_mono (nhdsWithin_mono c hsub)
  filter_upwards [he, self_mem_nhdsWithin] with d hd hbc
  exact fun hpair => hno ((pair_membership hbc hp hv hn hd hu hm).mp hpair)
  -- END PROOF

end LeanLibrary.FixedPairClopen
