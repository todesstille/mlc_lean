module

public import LeanLibrary.ComplexDynamics.GermTransfer.Defs

public section

namespace LeanLibrary.GermTransfer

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
open LeanLibrary.ExteriorLogarithm

theorem outside_distinct {c x y : ℂ} (hx : x ∈ outside c) (hy : y ∈ filled c) : x ≠ y := by
  -- BEGIN PROOF
  rintro rfl
  exact outside_iff.mp hx hy
  -- END PROOF

end LeanLibrary.GermTransfer
