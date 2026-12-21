module

public import LeanLibrary.ComplexDynamics.HighPotential.Defs

public section

namespace LeanLibrary.HighPotential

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
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration

theorem seed_error {c z : ℂ} {g : ℂ → ℂ}
    (he : logSize (highPoint c g z) = targetHeight c z + Real.log ‖g z‖)
    (hl : |Real.log ‖g z‖| ≤ Real.log 4) :
    |potential c (highPoint c g z) - targetHeight c z| ≤ logCost c + Real.log 4 := by
  -- BEGIN PROOF
  have hb : |potential c (highPoint c g z) - logSize (highPoint c g z)| ≤ logCost c := by
    simpa only [heightApprox, pow_zero, iterate_zero, id_eq, one_mul] using
      height_error 0 c (highPoint c g z)
  rw [he] at hb
  calc
    _ = |(potential c (highPoint c g z) - (targetHeight c z + Real.log ‖g z‖)) +
        Real.log ‖g z‖| := by rw [sub_add_eq_sub_sub, sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hb hl)
  -- END PROOF

end LeanLibrary.HighPotential
