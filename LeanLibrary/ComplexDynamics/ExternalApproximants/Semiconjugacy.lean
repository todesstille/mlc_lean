module

public import LeanLibrary.ComplexDynamics.ExternalApproximants.Defs

public section

namespace LeanLibrary.ExternalApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical

theorem external_equation {c z : ℂ} {F G : ℂ → ℂ} (hz : z ≠ 0)
    (he : G z ^ 2 = radicand c F z) :
    quadraticMap c (externalPoint G z) = externalPoint F (z^2) := by
  -- BEGIN PROOF
  rw [quadraticMap_def, externalPoint, div_pow, he, radicand, externalPoint]
  field_simp [hz]
  <;> ring
  -- END PROOF

end LeanLibrary.ExternalApproximants
