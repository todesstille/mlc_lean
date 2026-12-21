module

public import LeanLibrary.ComplexDynamics.QuadraticSecants.Defs

public section

namespace LeanLibrary.QuadraticSecants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion

theorem chord_diagonal (c : ℂ) (n : ℕ) (z : ℂ) :
    chordFactor c n z z = deriv ((quadraticMap c)^[n]) z := by
  -- BEGIN PROOF
  rw [Dynamics.deriv_iterate_eq_prod (fun _ _ => differentiableAt_quadraticMap c _)]
  simp only [chordFactor, deriv_quadraticMap, two_mul]
  -- END PROOF

end LeanLibrary.QuadraticSecants
