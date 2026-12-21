module

public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Defs

public section

namespace LeanLibrary.ParabolicCoordinate

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics

theorem infinity_decay {h : ℂ → ℂ} (hh : h ∈ baseClass) {w : ℂ} (hp : 0 < w.re)
    (ht : transit h w ≠ 0) (hs : ‖transit h w‖ ≤ radius) (hb : ‖transit h w‖ ≤ w.re⁻¹) :
    ‖infinityMap h w - w - 1‖ ≤ errInf * w.re ^ (-(1:ℝ)) := by
  -- BEGIN PROOF
  have he := (infinity_error hh hs ht).2
  rw [transit_involution hh] at he
  rw [Real.rpow_neg hp.le, Real.rpow_one]
  exact he.trans (mul_le_mul_of_nonneg_left hb (by norm_num [errInf]))
  -- END PROOF

end LeanLibrary.ParabolicCoordinate
