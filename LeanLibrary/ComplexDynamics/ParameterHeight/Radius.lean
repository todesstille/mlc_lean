module

public import LeanLibrary.ComplexDynamics.ParameterHeight.Defs

public section

namespace LeanLibrary.ParameterHeight

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights

theorem basin_range (c : ℂ) : 0 < basinRadius c ∧ basinRadius c ≤ 1 := by
  -- BEGIN PROOF
  have hd : 2 ≤ (quadraticPoly c).natDegree := by rw [natDegree_quadraticPoly]
  have hpos : 0 ≤ potential c 0 := Polynomial.dynamicalGreen_nonneg hd 0
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos)⟩
  -- END PROOF

end LeanLibrary.ParameterHeight
