module

public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Defs

public section

namespace LeanLibrary.ParabolicInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

theorem error_divide {A z v : ℂ} (ha : 1 ≤ ‖A‖) (hz : z ≠ 0) (hv : 1/2 ≤ ‖v‖)
    (hn : ‖v-1-A*z*v‖ ≤ 250000 * ‖z‖^2) :
    ‖(v-1-A*z*v)/(A*z*v)‖ ≤ errInf * ‖z‖ := by
  -- BEGIN PROOF
  have hz' := norm_pos_iff.mpr hz
  have ha' : 0 < ‖A‖ := by linarith
  have hv' : 0 < ‖v‖ := by linarith
  have hd : 0 < ‖A‖ * ‖z‖ * ‖v‖ := by positivity
  have hl : ‖z‖ / 2 ≤ ‖A‖ * ‖z‖ * ‖v‖ := by
    calc
      ‖z‖ / 2 = 1 * ‖z‖ * (1/2) := by ring
      _ ≤ ‖A‖ * ‖z‖ * ‖v‖ := by gcongr
  rw [norm_div, norm_mul, norm_mul]
  apply (div_le_iff₀ hd).mpr
  calc
    _ ≤ 250000 * ‖z‖^2 := hn
    _ = (errInf * ‖z‖) * (‖z‖ / 2) := by unfold errInf; ring
    _ ≤ (errInf * ‖z‖) * (‖A‖ * ‖z‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left hl (by unfold errInf; positivity)
  -- END PROOF

end LeanLibrary.ParabolicInfinity
