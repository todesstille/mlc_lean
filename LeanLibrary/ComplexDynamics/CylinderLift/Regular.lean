module

public import LeanLibrary.ComplexDynamics.CylinderLift.Defs

public section

namespace LeanLibrary.CylinderLift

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
open LeanLibrary.TwistedDomains LeanLibrary.CylinderProjection
open LeanLibrary.FixedPointFactor
open LeanLibrary.LiftIncrement

theorem regular_output {s a v y : ℂ} (hs : s ≠ 0) (he : (1-factor a v)*y = s) :
    v ∈ regularSet a ∧ tau a s v = y := by
  -- BEGIN PROOF
  have hn : 1 - factor a v ≠ 0 := by
    intro hzero
    apply hs
    simpa [hzero] using he.symm
  refine ⟨?_, ?_⟩
  · exact (sub_ne_zero.mp hn).symm
  · exact (div_eq_iff hn).mpr (by simpa only [mul_comm y] using he.symm)
  -- END PROOF

end LeanLibrary.CylinderLift
