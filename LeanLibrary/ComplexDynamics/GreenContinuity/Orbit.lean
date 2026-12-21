module

public import LeanLibrary.ComplexDynamics.GreenContinuity.Defs

public section

namespace LeanLibrary.GreenContinuity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError

theorem orbit_joint (n : ℕ) :
    Continuous (fun p : ℂ × ℂ => (quadraticMap p.1)^[n] p.2) := by
  -- BEGIN PROOF
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    simpa only [Function.iterate_succ_apply', quadraticMap_def, Pi.add_def, Pi.pow_def] using
      (ih.pow 2).add continuous_fst
  -- END PROOF

end LeanLibrary.GreenContinuity
