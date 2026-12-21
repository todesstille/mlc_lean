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

theorem chord_continuous (c : ℂ) (n : ℕ) :
    Continuous (fun p : ℂ × ℂ => chordFactor c n p.1 p.2) := by
  -- BEGIN PROOF
  unfold chordFactor
  refine continuous_finsetProd _ fun i _ => ?_
  have hi := (continuous_quadraticMap c).iterate i
  exact (hi.comp continuous_fst).add (hi.comp continuous_snd)
  -- END PROOF

end LeanLibrary.QuadraticSecants
