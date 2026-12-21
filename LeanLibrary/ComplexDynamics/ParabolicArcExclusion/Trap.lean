module

public import LeanLibrary.ComplexDynamics.ParabolicArcExclusion.Defs

public section

namespace LeanLibrary.ParabolicArcExclusion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift
open LeanLibrary.ParabolicIsolation
open LeanLibrary.IsolatedParabolicCycle
open LeanLibrary.DiskRadical LeanLibrary.DiskOmission
open LeanLibrary.InverseArc
open LeanLibrary.ThinArcLimit

theorem eventual_in_cycle {c x : ℂ} {m : ℕ} {P U : Set ℂ} (ht : TrappingCover c m P U)
    (hx : x ∈ juliaBoundary c) (he : ∀ᶠ k : ℕ in atTop, (quadraticMap c)^[k] x ∈ U) :
    ∀ᶠ k : ℕ in atTop, (quadraticMap c)^[k] x ∈ P := by
  -- BEGIN PROOF
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
  apply ht.trapped _ (boundary_iterate (boundary_julia c) k hx)
  intro n
  rw [← iterate_mul, ← iterate_add_apply]
  exact hN _ (by omega)
  -- END PROOF

end LeanLibrary.ParabolicArcExclusion
