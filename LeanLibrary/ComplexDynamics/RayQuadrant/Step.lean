module

public import LeanLibrary.ComplexDynamics.RayQuadrant.Defs

public section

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

theorem chain_signs {c : ℂ} {F : ℕ → ℂ → ℂ} (h : RootChain c F)
    (h0 : radiusSigns (fun _ => 4))
    (hi : ∀ n : ℕ, radiusSigns (F n) → radiusSigns (F (n+1))) (n : ℕ) :
    radiusSigns (F n) := by
  -- BEGIN PROOF
  induction n with
  | zero => simpa only [h.start] using h0
  | succ n ih => exact hi n ih
  -- END PROOF

end LeanLibrary.RayQuadrant
