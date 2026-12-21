module

public import LeanLibrary.ComplexDynamics.PetalDisks.Defs

public section

namespace LeanLibrary.PetalDisks

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate
open LeanLibrary.PetalEntry LeanLibrary.CriticalPetal LeanLibrary.CriticalOrbit LeanLibrary.TwistedDomains
open LeanLibrary.CriticalNeighborhood LeanLibrary.AbelContinuation
open LeanLibrary.CriticalFatou

theorem inverse_drift {z v : ℂ} {R : ℝ} (hr : 0 < R) (hn : z ≠ 0) (hv : v ≠ 0)
    (hs : ‖z‖ ≤ 2*‖v‖) (hd : ‖v-z‖ ≤ 4*R*‖z‖^2) :
    ‖(-v/2)⁻¹ - (-z/2)⁻¹‖ ≤ 16*R := by
  -- BEGIN PROOF
  have he : (-v / 2)⁻¹ - (-z / 2)⁻¹ = 2 * (v - z) / (v * z) := by
    field_simp [hn, hv]
    <;> ring
  rw [he, norm_div, norm_mul, norm_mul, Complex.norm_two]
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hn
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  apply (div_le_iff₀ (mul_pos hvp hzp)).mpr
  have hs' := mul_le_mul_of_nonneg_right hs (show 0 ≤ 8 * R * ‖z‖ by positivity)
  linarith only [mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2), hs']
  -- END PROOF

end LeanLibrary.PetalDisks
