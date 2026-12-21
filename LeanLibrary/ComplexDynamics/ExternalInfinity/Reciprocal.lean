module

public import LeanLibrary.ComplexDynamics.ExternalInfinity.Defs

public section

namespace LeanLibrary.ExternalInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries

theorem reciprocal_external (g : ℂ → ℂ) (z : ℂ) :
    (externalPoint g z)⁻¹ = inverseValue g z := by
  -- BEGIN PROOF
  exact inv_div _ _
  -- END PROOF

end LeanLibrary.ExternalInfinity
