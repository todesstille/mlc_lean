module

public import LeanLibrary.ComplexDynamics.HighUniformization.Defs

public section

namespace LeanLibrary.HighUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity

theorem high_eventual {c w : ℂ} {g : ℂ → ℂ} (hl : coversLarge g) (hw : w ∈ outside c) :
    ∃ n : ℕ, (quadraticMap c)^[n] w ∈ highPoint c g '' puncturedBall := by
  -- BEGIN PROOF
  obtain ⟨R, hR⟩ := hl.exists
  have hr := (basin_range c).1
  obtain ⟨n, hn⟩ :=
    ((outside_criterion.mp hw).eventually (eventually_gt_atTop (R / basinRadius c))).exists
  have hscale : R < ‖(basinRadius c : ℂ) * (quadraticMap c)^[n] w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm]
    exact (div_lt_iff₀ hr).mp hn
  obtain ⟨z, hz, he⟩ := hR _ hscale
  rw [← pole_scale c g z] at he
  exact ⟨n, z, hz, mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') he⟩
  -- END PROOF

end LeanLibrary.HighUniformization
