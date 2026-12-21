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

theorem nonfixed_near {c x : ℂ} (hn : quadraticMap c x ≠ x) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d in 𝓝 c, ∀ y ∈ ball x r, quadraticMap d y ≠ y := by
  -- BEGIN PROOF
  have hc : Continuous (fun w : ℂ × ℂ => quadraticMap w.1 w.2) := by
    simpa only [Function.iterate_one] using (LeanLibrary.HyperbolicComponents.joint_continuity 1).1
  have hn' : {w : ℂ × ℂ | quadraticMap w.1 w.2 ≠ w.2} ∈ 𝓝 (c, x) :=
    (isOpen_ne_fun hc continuous_snd).mem_nhds hn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn'
  refine ⟨r, hr, ?_⟩
  filter_upwards [ball_mem_nhds c hr] with d hd
  intro y hy
  apply hball (a := (d, y))
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨mem_ball.mp hd, mem_ball.mp hy⟩
  -- END PROOF

end LeanLibrary.RootRaySpecialization
