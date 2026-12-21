module

public import LeanLibrary.ComplexDynamics.ExteriorCluster.Defs

public section

namespace LeanLibrary.ExteriorCluster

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

theorem right_properties : IsOpen rightPlane ∧ IsPreconnected rightPlane ∧ (1 : ℂ) ∈ rightPlane := by
  -- BEGIN PROOF
  exact ⟨isOpen_lt continuous_const Complex.continuous_re,
    (convex_halfSpace_re_gt 0).isPreconnected, by norm_num [rightPlane]⟩
  -- END PROOF

end LeanLibrary.ExteriorCluster
