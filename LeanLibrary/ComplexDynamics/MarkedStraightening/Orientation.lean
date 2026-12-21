module

public import LeanLibrary.ComplexDynamics.MarkedStraightening.Defs

public section

namespace LeanLibrary.MarkedStraightening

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
open LeanLibrary.PositiveOrientation

theorem positive_transition {F G : ℂ ≃ₜ ℂ} {r : ℝ} (hr : 0 < r)
    (hw : windingOne (transition F G) r) : Direct (transition F G) := by
  -- BEGIN PROOF
  exact direct_of_circle (G.continuous.comp F.symm.continuous)
    (G.injective.comp F.symm.injective) hr hw
  -- END PROOF

end LeanLibrary.MarkedStraightening
