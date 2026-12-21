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

theorem error_identity {A z v : ℂ} (ha : A ≠ 0) (hz : z ≠ 0) (hv : v ≠ 0) :
    invertAt A (z*v) - invertAt A z - 1 = (v-1-A*z*v)/(A*z*v) := by
  -- BEGIN PROOF
  unfold invertAt
  field_simp [ha, hz, hv]
  ring
  -- END PROOF

end LeanLibrary.ParabolicInfinity
