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

theorem tau_fiber {a s v w : ℂ} (hs : s ≠ 0) (hv : v ∈ regularSet a) (hw : w ∈ regularSet a) :
    tau a s v = tau a s w ↔ factor a v = factor a w := by
  -- BEGIN PROOF
  change factor a v ≠ 1 at hv
  change factor a w ≠ 1 at hw
  unfold tau
  rw [div_eq_div_iff (sub_ne_zero.mpr hv.symm) (sub_ne_zero.mpr hw.symm)]
  constructor
  · intro he
    exact (sub_right_inj.mp (mul_left_cancel₀ hs he)).symm
  · intro he
    rw [he]
  -- END PROOF

end LeanLibrary.CylinderProjection
