module

public import LeanLibrary.ComplexDynamics.PetalPullback.Defs

public section

namespace LeanLibrary.PetalPullback

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit

theorem half_disk {R : ℝ} {w z : ℂ} {k : ℕ} (hw : w ∈ halfDomain R)
    (hz : w.re + (k:ℝ)/2 ≤ z.re) : ball z ((k:ℝ)/2) ⊆ halfDomain R := by
  -- BEGIN PROOF
  intro x hx
  have hd : ‖x - z‖ < (k : ℝ) / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hre := (abs_le.mp (Complex.abs_re_le_norm (x - z))).1
  rw [Complex.sub_re] at hre
  change R < w.re at hw
  change R < x.re
  linarith
  -- END PROOF

end LeanLibrary.PetalPullback
