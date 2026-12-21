module

public import LeanLibrary.ComplexDynamics.ExteriorCluster.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ExternalLimits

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
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster

def containedShifts (b : ℕ → ℂ) : Prop :=
  ∃ S : Set ℂ, IsCompact S ∧ S ⊆ rightPlane ∧ ∀ᶠ n in atTop, b n ∈ S

end LeanLibrary.ExternalLimits
