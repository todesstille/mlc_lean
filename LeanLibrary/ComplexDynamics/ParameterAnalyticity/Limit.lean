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

theorem roots_converge {c : ℂ} (hc : c ∈ escapingParameters)
    (ht : Tendsto (fun p : ℕ × ℂ => -Complex.log (orbitProduct p.1 p.2) / (2:ℂ)^p.1)
      (around c) (𝓝 0)) :
    Tendsto (fun p : ℕ × ℂ => orbitRoot p.1 p.2) (around c) (𝓝 (parameterCoord c)) := by
  -- BEGIN PROOF
  have hp := (parameter_continuous hc).tendsto.comp (around_projections c).2
  have he := (Complex.continuous_exp.tendsto 0).comp ht
  simpa only [orbitRoot, Function.comp_def, Complex.exp_zero, mul_one] using hp.mul he
  -- END PROOF

end LeanLibrary.ParameterAnalyticity
