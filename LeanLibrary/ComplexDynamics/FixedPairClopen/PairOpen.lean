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

theorem fixed_pair_open {c u : ℂ} {n : ℕ} (hc : c ∈ beyondCardioid) (hn : 0 < n)
    (hu : periodicDirection n u) (ht : fixedPair c u)
    (hr : ∀ x : ℂ, quadraticMap c x = x → 1 < ‖deriv ((quadraticMap c)^[n]) x‖) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, fixedPair d u := by
  -- BEGIN PROOF
  obtain ⟨x, hl, hk⟩ := ht
  have hx := pair_fixed hc.1 hu.1 hl ⟨x, hl, hk⟩
  have hv := square_period hu
  exact persist_pair hc.1 hn hu.1 hu.2 hl hv.1 hv.2 hk (hr x hx)
  -- END PROOF

end LeanLibrary.FixedPairClopen
