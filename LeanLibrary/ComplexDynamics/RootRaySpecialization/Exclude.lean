module

public import LeanLibrary.ComplexDynamics.RootRaySpecialization.Defs

public section

namespace LeanLibrary.RootRaySpecialization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar
open LeanLibrary.UniformRayBand
open LeanLibrary.RayTailContraction
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ClosedRay
open LeanLibrary.SeparatedLanding
open LeanLibrary.QuadraticRigidity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential
open LeanLibrary.BoundaryParametrization
open LeanLibrary.ExternalEscape LeanLibrary.FixedRayCycle
open LeanLibrary.CompactAccess
open LeanLibrary.PrimaryPortrait
open LeanLibrary.PeriodicFiber
open LeanLibrary.FullPrimaryPortrait LeanLibrary.SemicircleLift LeanLibrary.RayExceptions LeanLibrary.PrimaryRayPeriod
open LeanLibrary.FixedPointAccess
open LeanLibrary.HyperbolicComponents LeanLibrary.CanonicalRays
open LeanLibrary.RayPersistence
open LeanLibrary.HyperbolicLanding
open LeanLibrary.ClosedComponents LeanLibrary.HyperbolicBoundary LeanLibrary.ConstantPortrait
open LeanLibrary.DividingFixedPoint
open LeanLibrary.CardioidPortrait LeanLibrary.PeriodicLanding LeanLibrary.PeriodicDirections LeanLibrary.ParabolicAccess

theorem exclude_near {c x u : ℂ} {n : ℕ} (hc : c ∈ mandelbrotSet) (hn : 0 < n)
    (hu : periodicDirection n u) (hl : landsAt c u x) (hr : 1 < ‖deriv ((quadraticMap c)^[n]) x‖)
    (hf : ∃ r : ℝ, 0 < r ∧ ∀ᶠ d in 𝓝 c, ∀ y ∈ ball x r, quadraticMap d y ≠ y)
    (hi : ∀ d ∈ mandelbrotSet, ∀ y, landsAt d u y → fixedPair d u → quadraticMap d y = y) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, ¬ fixedPair d u := by
  -- BEGIN PROOF
  obtain ⟨r, hr0, hfree⟩ := hf
  have hfree' : ∀ᶠ d in 𝓝[mandelbrotSet] c, ∀ y ∈ ball x r, quadraticMap d y ≠ y :=
    hfree.filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ d in 𝓝[mandelbrotSet] c, d ∈ mandelbrotSet := self_mem_nhdsWithin
  filter_upwards [hmem, hfree', stable_landing hc hu.1 hn hu.2 hl hr hr0] with d hd havoid hnear
  intro hpair
  obtain ⟨y, hy, hy2⟩ := hpair
  exact havoid y (hnear y hy) (hi d hd y hy ⟨y, hy, hy2⟩)
  -- END PROOF

end LeanLibrary.RootRaySpecialization
