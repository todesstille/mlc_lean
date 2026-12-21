module

public import LeanLibrary.ComplexDynamics.MandelbrotUniformization.Defs

public section

namespace LeanLibrary.MandelbrotUniformization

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
open LeanLibrary.ParameterAnalyticity
open LeanLibrary.ParameterInfinity
open LeanLibrary.ExteriorProperness
open LeanLibrary.ProperDiskMap
open LeanLibrary.BranchImages
open LeanLibrary.RegularDisk
open LeanLibrary.ProperFibers
open LeanLibrary.ConstantPortrait
open LeanLibrary.DiskDegreeOne
open LeanLibrary.ExternalCoordinate

theorem outside_inverse {c : ℂ} (hc : c ∈ escapingParameters) :
    c⁻¹ ∈ exteriorDomain ∧ exteriorCoord c⁻¹ = parameterCoord c := by
  -- BEGIN PROOF
  have hn : c ≠ 0 := fun h => hc (h.symm ▸ zero_mem_mandelbrotSet)
  refine ⟨Or.inr (by simpa only [inv_inv] using hc), ?_⟩
  simp only [exteriorCoord, ite_eq_right (inv_ne_zero hn), inv_inv]
  -- END PROOF

end LeanLibrary.MandelbrotUniformization
