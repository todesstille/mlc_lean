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

theorem tau_maps {a s : ℂ} (hs : s ≠ 0) :
    MapsTo (tau a s) (regularSet a) (punctures s) := by
  -- BEGIN PROOF
  intro w hw
  change factor a w ≠ 1 at hw
  have hd : 1 - factor a w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hf : factor a w ≠ 0 := Complex.exp_ne_zero _
  change s / (1 - factor a w) ≠ 0 ∧ s / (1 - factor a w) ≠ s
  refine ⟨div_ne_zero hs hd, ?_⟩
  intro he
  have he' := (div_eq_iff hd).mp he
  have hprod : s * factor a w = 0 := by linear_combination he'
  exact (mul_ne_zero hs hf) hprod
  -- END PROOF

end LeanLibrary.CylinderProjection
