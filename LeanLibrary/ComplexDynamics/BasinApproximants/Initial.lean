module

public import LeanLibrary.ComplexDynamics.BasinApproximants.Defs

public section

namespace LeanLibrary.BasinApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk

theorem high_start (c : ℂ) : HighApprox c (fun _ => 4) := by
  -- BEGIN PROOF
  refine ⟨analyticOnNhd_const, ?_, ?_, fun _ hz => initial_height c hz⟩
  · norm_num [realStart]
  · intro z hz
    norm_num
  -- END PROOF

end LeanLibrary.BasinApproximants
