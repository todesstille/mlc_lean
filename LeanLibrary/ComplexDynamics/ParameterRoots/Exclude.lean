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

theorem nonzero_factors {n : ℕ} {c : ℂ} (hc : c ∈ escapingParameters) (hs : orbitProduct n c ≠ 0) :
    orbitRoot n c ≠ 0 ∧ criticalIter n c ≠ 0 := by
  -- BEGIN PROOF
  have hp : parameterCoord c ≠ 0 := fun he => (parameter_maps hc).2 (mem_singleton_iff.mpr he)
  refine ⟨mul_ne_zero hp (Complex.exp_ne_zero _), ?_⟩
  intro he
  exact hs (by simp [orbitProduct, he])
  -- END PROOF

end LeanLibrary.ParameterRoots
