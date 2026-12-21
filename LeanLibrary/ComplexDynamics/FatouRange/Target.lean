module

public import LeanLibrary.ComplexDynamics.FatouRange.Defs

public section

namespace LeanLibrary.FatouRange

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
open LeanLibrary.PetalDisks LeanLibrary.AbelDistortion

theorem small_normalized {R : ℝ} (hr : 0 < R) {p y : ℂ} (hp : 1/2 ≤ ‖p‖)
    (hy : ‖y‖ < R/8) : y/((R:ℂ)*p) ∈ ball (0 : ℂ) (1/4) := by
  -- BEGIN PROOF
  rw [mem_ball_zero_iff, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hp' : 0 < ‖p‖ := by linarith
  apply (div_lt_iff₀ (mul_pos hr hp')).mpr
  linarith [mul_le_mul_of_nonneg_left hp hr.le]
  -- END PROOF

end LeanLibrary.FatouRange
