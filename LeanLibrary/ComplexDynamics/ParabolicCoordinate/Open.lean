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

theorem attracting_open {h : ℂ → ℂ} (hh : h ∈ baseClass) {R : ℝ} (hr : 0 < R) :
    IsOpen (attracting h R) := by
  -- BEGIN PROOF
  have ho : IsOpen (rightPlane R) := isOpen_lt continuous_const Complex.continuous_re
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hn : z ≠ 0 := by
    rintro rfl
    change R < (transit h 0).re at hz
    simp [transit, invertAt, hr.not_gt] at hz
  have ha : AnalyticAt ℂ (transit h) z := transit_analytic (coeff_ne hh) hn
  exact ha.continuousAt (ho.mem_nhds hz)
  -- END PROOF

end LeanLibrary.ParabolicCoordinate
