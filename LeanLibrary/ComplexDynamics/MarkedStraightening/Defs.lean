module

public import LeanLibrary.ComplexDynamics.PositiveOrientation.Result

@[expose] public section
noncomputable section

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

structure Straightens (p : ℂ → ℂ) (K : Set ℂ) (c : ℂ) (F : ℂ ≃ₜ ℂ) : Prop where
  filled_image : F '' K = filled c
  conjugates : ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧
    ∀ z ∈ U, F (p z) = quadraticMap c (F z)

def transition (F G : ℂ ≃ₜ ℂ) : ℂ → ℂ := fun z => G (F.symm z)

end LeanLibrary.MarkedStraightening
