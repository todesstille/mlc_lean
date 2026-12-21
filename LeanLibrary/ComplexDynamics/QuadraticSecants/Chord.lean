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

theorem chord_identity (c : ℂ) (n : ℕ) (z w : ℂ) :
    (quadraticMap c)^[n] z - (quadraticMap c)^[n] w = chordFactor c n z w * (z-w) := by
  -- BEGIN PROOF
  induction n with
  | zero => simp [chordFactor]
  | succ n ih =>
      have he : chordFactor c (n + 1) z w =
          chordFactor c n z w * ((quadraticMap c)^[n] z + (quadraticMap c)^[n] w) := by
        simp only [chordFactor, Finset.prod_range_succ]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', quadraticMap_def,
        quadraticMap_def, add_sub_add_right_eq_sub, sq_sub_sq, ih, he]
      ring
  -- END PROOF

end LeanLibrary.QuadraticSecants
