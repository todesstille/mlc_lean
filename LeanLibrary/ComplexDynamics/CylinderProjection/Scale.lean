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

theorem factor_size (a w : ℂ) : ‖factor a w‖ = endScale a w := by
  -- BEGIN PROOF
  rw [factor, Complex.norm_exp, endScale, mul_assoc]
  congr 1
  simp only [kappa, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring
  -- END PROOF

end LeanLibrary.CylinderProjection
