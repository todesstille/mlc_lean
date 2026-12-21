module

public import LeanLibrary.ComplexDynamics.BottcherUniqueness.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.RayQuadrant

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
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness

def radiusSigns (f : ℂ → ℂ) : Prop :=
  ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ (f s).re ∧ (f s).im ≤ 0
def fourth (z : ℂ) : Prop := 0 < z.re ∧ z.im < 0

end LeanLibrary.RayQuadrant
