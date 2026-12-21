module

public import LeanLibrary.ComplexDynamics.ParabolicIsolation.Defs

public section

namespace LeanLibrary.ParabolicIsolation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift

theorem high_invariant {W f : ℂ → ℂ} {a : ℂ} {r T : ℝ}
    (hi : highPetal W T ⊆ ball a r) (hn : a ∉ highPetal W T)
    (hd : ∀ z ∈ ball a r, z ≠ a → f z ≠ a ∧ (W z).re + 1/2 ≤ (W (f z)).re) :
    MapsTo f (highPetal W T) (highPetal W T) := by
  -- BEGIN PROOF
  intro z hz
  have hne : z ≠ a := fun h => hn (h ▸ hz)
  have hstep := (hd z (hi hz) hne).2
  change T < (W (f z)).re
  have hstart : T < (W z).re := hz
  linarith
  -- END PROOF

end LeanLibrary.ParabolicIsolation
