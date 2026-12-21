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

theorem attracting_analytic {h : ℂ → ℂ} (hh : h ∈ baseClass) {R : ℝ} (hr : 0 < R) :
    AnalyticOnNhd ℂ (transit h) (attracting h R) := by
  -- BEGIN PROOF
  intro z hz
  have hn : z ≠ 0 := by
    rintro rfl
    have hz' : R < (transit h 0).re := hz
    exact (not_lt_of_ge hr.le) (by simpa [transit, invertAt] using hz')
  exact transit_analytic (coeff_ne hh) hn
  -- END PROOF

end LeanLibrary.ParabolicCoordinate
