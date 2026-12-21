module

public import LeanLibrary.ComplexDynamics.HighContraction.Defs

public section

namespace LeanLibrary.HighContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants

theorem high_first_diff {f g : ℂ → ℂ} {z : ℂ} (hf : ‖f z‖ ≤ 4) (hg : ‖g z‖ ≤ 4) :
    ‖f z - g z‖ ≤ neighborBound 0 := by
  -- BEGIN PROOF
  have hb := norm_sub_le (f z) (g z)
  simp only [neighborBound, pow_zero, mul_one]
  linarith
  -- END PROOF

end LeanLibrary.HighContraction
