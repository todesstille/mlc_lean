module

public import LeanLibrary.ComplexDynamics.ParameterRoots.Defs

public section

namespace LeanLibrary.ParameterRoots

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

theorem exp_correction {x : ℂ} (hx : x ≠ 0) (n : ℕ) :
    Complex.exp (-Complex.log x / (2:ℂ)^n) ^ ((2:ℕ)^n) = x⁻¹ := by
  -- BEGIN PROOF
  have hn : (2 : ℂ)^n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [← Complex.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ hn,
    Complex.exp_neg, Complex.exp_log hx]
  -- END PROOF

end LeanLibrary.ParameterRoots
