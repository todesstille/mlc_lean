module

public import LeanLibrary.ComplexDynamics.RootRaySpecialization.Fixed
public import LeanLibrary.ComplexDynamics.RootRaySpecialization.Square
public import LeanLibrary.ComplexDynamics.RootRaySpecialization.Nonfixed
public import LeanLibrary.ComplexDynamics.RootRaySpecialization.NonfixedNear
public import LeanLibrary.ComplexDynamics.RootRaySpecialization.Exclude
public import LeanLibrary.ComplexDynamics.RootRaySpecialization.UniqueNeutral
public import LeanLibrary.ComplexDynamics.RootRaySpecialization.Closure

public section
noncomputable section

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

variable {n : ℕ} {u c x a : ℂ}

theorem specialize_pair (hc : c ∈ closure mainCardioid) (ha : quadraticMap c a = a)
    (hd : ‖deriv (quadraticMap c) a‖ = 1)
    (hn : 0 < n) (hu : periodicDirection n u) (hne : u ≠ u^2)
    (ht : ∃ᶠ d in 𝓝[mandelbrotSet] c, fixedPair d u) :
    landsAt c u a := by
  have hm := (cardioid_limit hc).1
  obtain ⟨y,hy,_⟩ := end_exists hm hn hu
  rcases snail_for_ray (chosen_chart hm) hu.1 hn hu.2 hy with hr | he
  · have hf := repelling_nonfixed hc hn hu (square_period hu) hne hy hr
    exact (ht (exclude_near hm hn hu hy hr (nonfixed_near hf)
      (fun _ hw _ => pair_fixed hw hu.1))).elim
  · have hf := endpoint_fixed (chosen_chart hm).toExternalSeries hu.1 hu.2 hy
    exact neutral_at_root ha hd hn hf he ▸ hy

end LeanLibrary.RootRaySpecialization
