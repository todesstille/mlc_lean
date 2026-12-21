module

public import LeanLibrary.ComplexDynamics.CriticalProduct.Defs

public section

namespace LeanLibrary.CriticalProduct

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

theorem product_formula {c : ℂ} (hc : c ∈ escapingParameters) (n : ℕ) :
    orbitProduct n c = basinSeries c (iterCoord n c) := by
  -- BEGIN PROOF
  obtain ⟨hz, he⟩ := critical_data hc
  have hi : criticalIter n c = highPoint c (basinSeries c) (highIter c n (criticalCoord c)) := by
    exact (congrArg ((quadraticMap c)^[n]) he.symm).trans
      (high_iterate (basin_series c) hz n)
  have hn : highIter c n (criticalCoord c) ≠ 0 :=
    mem_singleton_iff.not.mp (step_domain c hz n).2
  have hr : (basinRadius c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (basin_range c).1.ne'
  rw [orbitProduct, hi, parameterCoord, ← squareIter, ← step_power, highPoint, iterCoord]
  exact mul_div_cancel₀ _ (mul_ne_zero hr hn)
  -- END PROOF

end LeanLibrary.CriticalProduct
