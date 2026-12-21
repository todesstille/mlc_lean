module

public import LeanLibrary.ComplexDynamics.QuadraticRigidity.Defs

public section

namespace LeanLibrary.QuadraticRigidity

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

theorem lift_limit {c x : ℂ} {g : ℂ → ℂ} {b : ℕ → ℂ} (h : ExteriorChart c g)
    (hb : ∀ n, b n ∈ outside c) (hl : Tendsto b atTop (𝓝 x)) :
    Tendsto (fun n => externalPoint g (diskCoord g (b n))) atTop (𝓝 x) := by
  -- BEGIN PROOF
  exact hl.congr fun n => ((inverse_on h).2 (hb n)).symm
  -- END PROOF

end LeanLibrary.QuadraticRigidity
