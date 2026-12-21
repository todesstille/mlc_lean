module

public import LeanLibrary.ComplexDynamics.ParameterAnalyticity.Defs

public section

namespace LeanLibrary.ParameterAnalyticity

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
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability
open LeanLibrary.CriticalCoordinate
open LeanLibrary.ParameterContinuity
open LeanLibrary.CriticalProduct
open LeanLibrary.ParameterRoots

theorem root_exponent {c : ℂ} (ht : Tendsto (fun p : ℕ × ℂ => orbitProduct p.1 p.2) (around c) (𝓝 1)) :
    Tendsto (fun p : ℕ × ℂ => -Complex.log (orbitProduct p.1 p.2) / (2:ℂ)^p.1)
      (around c) (𝓝 0) := by
  -- BEGIN PROOF
  have hl : Tendsto (fun p : ℕ × ℂ => Complex.log (orbitProduct p.1 p.2)) (around c) (𝓝 0) := by
    simpa only [Function.comp_def, Complex.log_one] using (continuousAt_clog one_mem_slitPlane).tendsto.comp ht
  have hn : Tendsto (fun p : ℕ × ℂ => ‖Complex.log (orbitProduct p.1 p.2)‖) (around c) (𝓝 0) := by
    simpa only [norm_zero] using hl.norm
  refine squeeze_zero_norm (fun p => ?_) hn
  rw [norm_div, norm_neg, norm_pow, Complex.norm_two]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  -- END PROOF

end LeanLibrary.ParameterAnalyticity
