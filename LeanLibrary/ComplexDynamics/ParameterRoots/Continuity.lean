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

theorem product_continuous {c : ℂ} (hc : c ∈ escapingParameters) (n : ℕ) : ContinuousAt (orbitProduct n) c := by
  -- BEGIN PROOF
  exact ((parameter_continuous hc).pow ((2 : ℕ) ^ n)).mul
    (orbit_analytic n c (mem_univ c)).continuousAt
  -- END PROOF

end LeanLibrary.ParameterRoots
