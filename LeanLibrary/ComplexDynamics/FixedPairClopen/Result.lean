module

public import LeanLibrary.ComplexDynamics.FixedPairClopen.ExceptionalPair
public import LeanLibrary.ComplexDynamics.FixedPairClopen.RepellingReturn
public import LeanLibrary.ComplexDynamics.FixedPairClopen.PairOpen
public import LeanLibrary.ComplexDynamics.FixedPairClopen.Exclude
public import LeanLibrary.ComplexDynamics.FixedPairClopen.Regular
public import LeanLibrary.ComplexDynamics.FixedPairClopen.Local
public import LeanLibrary.ComplexDynamics.FixedPairClopen.Constant

public section
noncomputable section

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

variable {S : Set ℂ} {c d u : ℂ} {n : ℕ}

theorem pair_stable (hc : c ∈ beyondCardioid) (hn : 0 < n)
    (hu : periodicDirection n u) (ht : fixedPair c u) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, fixedPair d u :=
  fixed_pair_open hc hn hu ht (fun _ hx => outside_power hc hx hn)

theorem nonpair_stable (hc : c ∈ beyondCardioid) (hn : 0 < n)
    (hu : periodicDirection n u) (hne : u ≠ u^2) (ha : ¬ fixedPair c u) :
    ∀ᶠ d in 𝓝[beyondCardioid] c, ¬ fixedPair d u := by
  by_cases he : exceptional n c
  · obtain ⟨v,p,hp,hv,hv',ht⟩ := exceptional_pair hc hn he
    exact other_pair_excludes hc hp hv hv' ht hu.1 hne ha (pair_stable hc hp hv ht)
  · exact regular_apart hc hn hu he ha

theorem fixed_pair_constant (hs : IsPreconnected S) (hi : S ⊆ beyondCardioid)
    (hn : 0 < n) (hu : periodicDirection n u) (hne : u ≠ u^2) (hc : c ∈ S) (hd : d ∈ S) :
    fixedPair c u ↔ fixedPair d u := by
  apply pair_constant hs _ hc hd
  intro z hz
  exact local_equivalence (P := fun w => fixedPair w u) hi (pair_stable (hi hz) hn hu)
    (nonpair_stable (hi hz) hn hu hne)

end LeanLibrary.FixedPairClopen
