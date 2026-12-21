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

theorem infinity_analytic {h : ℂ → ℂ} (hh : h ∈ baseClass) {w : ℂ} (hw : w ≠ 0)
    (ht : transit h w ≠ 0) (hs : ‖transit h w‖ ≤ radius) :
    AnalyticAt ℂ (infinityMap h) w := by
  -- BEGIN PROOF
  have hb : transit h w ∈ ball (0 : ℂ) (1/2) :=
    mem_ball_zero_iff.mpr (hs.trans_lt (by norm_num [radius]))
  have hi : AnalyticAt ℂ (transit h) w := transit_analytic (coeff_ne hh) hw
  have hm := ((base_data hh).analytic _ hb).comp_of_eq hi rfl
  have ho : AnalyticAt ℂ (transit h) (h (transit h w)) :=
    transit_analytic (coeff_ne hh) (infinity_error hh hs ht).1
  exact ho.comp_of_eq hm rfl
  -- END PROOF

end LeanLibrary.ParabolicCoordinate
