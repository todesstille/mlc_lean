module

public import LeanLibrary.ComplexDynamics.ExteriorStability.Defs

public section

namespace LeanLibrary.ExteriorStability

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

theorem all_subsequences {u : ℕ → ℂ} {w : ℂ}
    (hs : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ s : ℕ → ℕ,
      Tendsto (fun n => u (ns (s n))) atTop (𝓝 w)) :
    Tendsto u atTop (𝓝 w) := by
  -- BEGIN PROOF
  exact Filter.tendsto_of_subseq_tendsto hs
  -- END PROOF

end LeanLibrary.ExteriorStability
