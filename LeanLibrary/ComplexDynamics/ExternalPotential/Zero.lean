module

public import LeanLibrary.ComplexDynamics.ExternalPotential.Defs

public section

namespace LeanLibrary.ExternalPotential

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate

theorem potential_zero {c w : ℂ} : potential c w = 0 ↔ w ∈ (quadraticPoly c).filledJuliaSet := by
  -- BEGIN PROOF
  exact Polynomial.dynamicalGreen_eq_zero_iff (by simp)
  -- END PROOF

end LeanLibrary.ExternalPotential
