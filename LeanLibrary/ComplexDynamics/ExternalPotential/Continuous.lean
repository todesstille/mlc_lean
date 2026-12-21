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

theorem continuous_potential (c : ℂ) : Continuous (potential c) := by
  -- BEGIN PROOF
  exact Polynomial.continuous_dynamicalGreen (by simp : 2 ≤ (quadraticPoly c).natDegree)
  -- END PROOF

end LeanLibrary.ExternalPotential
