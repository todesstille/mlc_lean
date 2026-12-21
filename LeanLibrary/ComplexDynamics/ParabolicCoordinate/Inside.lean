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

theorem attracting_size {h : ℂ → ℂ} (hh : h ∈ baseClass) {R : ℝ} (hr : outerRadius < R)
    {z : ℂ} (hz : z ∈ attracting h R) :
    z ≠ 0 ∧ ‖z‖ ≤ radius := by
  -- BEGIN PROOF
  have hz' : R < (transit h z).re := hz
  have ho : 0 < outerRadius := by norm_num [outerRadius]
  have hn := (hr.trans hz').le.trans (Complex.re_le_norm (transit h z))
  have ht : transit h z ≠ 0 := norm_pos_iff.mp (ho.trans_le hn)
  have hc := (transit_nonzero hh ht).2
  have hb := transit_bound hh (transit h z)
  rw [transit_involution hh z] at hc hb
  exact ⟨hc, hb.trans ((inv_anti₀ ho hn).trans (by norm_num [outerRadius, radius]))⟩
  -- END PROOF

end LeanLibrary.ParabolicCoordinate
