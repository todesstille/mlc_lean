module

public import LeanLibrary.ComplexDynamics.ExternalApproximants.Defs

public section

namespace LeanLibrary.ExternalApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical

theorem next_escape {c : ℂ} {F G : ℂ → ℂ} (ha : Approx c F)
    (hi : ∀ w : ℂ, quadraticMap c w ∈ outside c ↔ w ∈ outside c)
    (he : ∀ z ∈ puncturedBall, quadraticMap c (externalPoint G z) = externalPoint F (z^2)) :
    MapsTo (externalPoint G) puncturedBall (outside c) := by
  -- BEGIN PROOF
  intro z hz
  apply (hi (externalPoint G z)).mp
  rw [he z hz]
  exact ha.escapes (punctured_square hz)
  -- END PROOF

end LeanLibrary.ExternalApproximants
