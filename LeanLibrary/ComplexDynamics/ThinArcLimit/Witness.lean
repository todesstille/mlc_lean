module

public import LeanLibrary.ComplexDynamics.ThinArcLimit.Defs

public section

namespace LeanLibrary.ThinArcLimit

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

theorem escape_probe {c x : ℂ} {ε R : ℝ} (hx : x ∈ juliaBoundary c) (he : 0 < ε) :
    ∃ w, dist w x < ε/16 ∧ ∀ᶠ k : ℕ in atTop,
      R < dist ((quadraticMap c)^[k] w) ((quadraticMap c)^[k] x) := by
  -- BEGIN PROOF
  obtain ⟨w, hw, hdist⟩ := outside_probe hx (show 0 < ε / 16 by positivity)
  obtain ⟨K, hK⟩ := boundary_bounded (boundary_compact c)
  refine ⟨w, hdist, ?_⟩
  have hevent : ∀ᶠ k : ℕ in atTop, R + K + 1 ≤ ‖(quadraticMap c)^[k] w‖ :=
    tendsto_atTop.mp (outside_criterion.mp hw) (R + K + 1)
  filter_upwards [hevent] with k hk
  have hbound := hK _ (boundary_iterate (boundary_julia c) k hx)
  have htriangle := dist_triangle ((quadraticMap c)^[k] w) ((quadraticMap c)^[k] x) 0
  simp only [dist_zero_right] at htriangle
  linarith
  -- END PROOF

end LeanLibrary.ThinArcLimit
