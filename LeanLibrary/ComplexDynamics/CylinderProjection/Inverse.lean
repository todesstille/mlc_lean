module

public import LeanLibrary.ComplexDynamics.CylinderProjection.Defs

public section

namespace LeanLibrary.CylinderProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation

theorem tau_onto {a s : ℂ} (ha : a ≠ 0) (hs : s ≠ 0) :
    SurjOn (tau a s) (regularSet a) (punctures s) := by
  -- BEGIN PROOF
  intro z hz
  obtain ⟨hz₀, hzs⟩ := hz
  have hlog : 1 - s / z ≠ 0 := by
    intro he
    have hsz := (div_eq_iff hz₀).mp (sub_eq_zero.mp he).symm
    rw [one_mul] at hsz
    exact hzs hsz.symm
  have hk : -kappa * a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr kappa_size.2.2) ha
  let w := log (1 - s / z) / (-kappa * a)
  have heq : factor a w = 1 - s / z := by
    rw [factor]
    dsimp only [w]
    rw [mul_div_cancel₀ _ hk, Complex.exp_log hlog]
  have hden : 1 - factor a w = s / z := by rw [heq, sub_sub_cancel]
  refine ⟨w, ?_, ?_⟩
  · intro h
    exact (div_ne_zero hs hz₀) (by rw [← hden, h, sub_self])
  · rw [tau, hden, div_div_eq_mul_div, mul_div_cancel_left₀ z hs]
  -- END PROOF

end LeanLibrary.CylinderProjection
