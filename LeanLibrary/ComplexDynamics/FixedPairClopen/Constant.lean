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

theorem pair_constant {S : Set ℂ} {u : ℂ} (hs : IsPreconnected S)
    (hl : ∀ c ∈ S, ∀ᶠ d in 𝓝[S] c, fixedPair c u ↔ fixedPair d u)
    {c d : ℂ} (hc : c ∈ S) (hd : d ∈ S) : fixedPair c u ↔ fixedPair d u := by
  -- BEGIN PROOF
  exact constant_on_subtype (P := fun e => fixedPair e u) hs
    (clopen_on_subtype (local_on_subtype hl)) hc hd
  -- END PROOF

end LeanLibrary.FixedPairClopen
