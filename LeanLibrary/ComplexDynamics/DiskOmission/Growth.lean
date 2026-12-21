module

public import LeanLibrary.ComplexDynamics.DiskOmission.Defs

public section

namespace LeanLibrary.DiskOmission

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding

theorem growth_and_omission {f : ℂ → ℂ} {w a : ℂ} (hf : IsSchlicht f)
    (hw : w ∈ unitBall) (ha : a ∉ f '' unitBall) :
    ‖f w‖ ≤ omitFactor w * ‖a‖ := by
  -- BEGIN PROOF
  have hb := (Complex.norm_bounds_of_isSchlicht hf hw).2
  have ha' := Complex.one_fourth_le_norm_of_notMem_image_of_isSchlicht hf ha
  have hnonneg : 0 ≤ ‖w‖ / (1 - ‖w‖) ^ 2 := by positivity
  unfold omitFactor
  calc
    ‖f w‖ ≤ ‖w‖ / (1 - ‖w‖) ^ 2 := hb
    _ ≤ (4 * ‖a‖) * (‖w‖ / (1 - ‖w‖) ^ 2) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 4 * ‖a‖) hnonneg
    _ = _ := by ring
  -- END PROOF

end LeanLibrary.DiskOmission
