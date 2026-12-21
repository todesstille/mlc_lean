module

public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Defs

public section

namespace LeanLibrary.ExteriorLogarithm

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
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion

theorem outside_iff {w c : ℂ} : w ∈ outside c ↔ w ∉ filled c := by
  -- BEGIN PROOF
  rfl
  -- END PROOF

end LeanLibrary.ExteriorLogarithm
