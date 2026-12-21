module

public import LeanLibrary.ComplexDynamics.PositiveOrientation.Defs

public section

namespace LeanLibrary.PositiveOrientation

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
open LeanLibrary.ExternalLimits
open LeanLibrary.QuadraticRigidity

theorem circle_of_direct {H : ℂ → ℂ} {r : ℝ} (h : Direct H) (hr : 0 < r) : windingOne H r := by
  -- BEGIN PROOF
  obtain ⟨A, ha, he⟩ := h
  have hs : sphere (0 : ℂ) r ⊆ puncturedPlane := by
    intro w hw hzero
    have hz : w = 0 := mem_singleton_iff.mp hzero
    subst w
    have heq : r = 0 := by simpa using (mem_sphere.mp hw).symm
    exact hr.ne' heq
  exact ⟨A, ha.mono hs, fun w hw ↦ he w (hs hw)⟩
  -- END PROOF

end LeanLibrary.PositiveOrientation
