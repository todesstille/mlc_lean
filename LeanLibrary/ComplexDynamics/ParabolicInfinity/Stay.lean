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

theorem nonzero_image {h : ℂ → ℂ} (hh : h ∈ baseClass) {z : ℂ} (hn : z ≠ 0)
    (hv : 1/2 ≤ ‖slopeMap h z‖) : h z ≠ 0 := by
  -- BEGIN PROOF
  rw [← slope_product (base_data hh) z]
  exact mul_ne_zero hn (norm_pos_iff.mp (by linarith))
  -- END PROOF

end LeanLibrary.ParabolicInfinity
