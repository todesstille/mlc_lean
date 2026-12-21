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

theorem transition_properties (F G : ℂ ≃ₜ ℂ) :
    Continuous (transition F G) ∧ Injective (transition F G) ∧ ∀ z, transition F G (F z) = G z := by
  -- BEGIN PROOF
  exact ⟨G.continuous.comp F.symm.continuous, G.injective.comp F.symm.injective,
    fun z => congrArg G (F.symm_apply_apply z)⟩
  -- END PROOF

end LeanLibrary.MarkedStraightening
