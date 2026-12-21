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

theorem tau_derivative {a s w : ℂ} (hs : s ≠ 0) (hw : w ∈ regularSet a) :
    HasDerivAt (tau a s) (kappa*a/s * tau a s w * (s - tau a s w)) w := by
  -- BEGIN PROOF
  change factor a w ≠ 1 at hw
  have hn : 1 - factor a w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hl : HasDerivAt (fun z : ℂ => (-kappa * a) * z) (-kappa * a) w := by
    simpa only [mul_one] using (hasDerivAt_id' w).const_mul (-kappa * a)
  have hf : HasDerivAt (factor a) (factor a w * (-kappa * a)) w := hl.cexp
  have hd := (hasDerivAt_const w s).fun_div (hf.const_sub 1) hn
  have he : (0 * (1-factor a w) - s * (-(factor a w * (-kappa * a)))) /
      (1-factor a w)^2 = kappa*a/s * tau a s w * (s - tau a s w) := by
    unfold tau
    field_simp [hs, hn]
    ring
  rw [← he]
  exact hd
  -- END PROOF

end LeanLibrary.CylinderProjection
