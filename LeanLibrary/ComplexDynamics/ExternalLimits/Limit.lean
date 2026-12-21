module

public import LeanLibrary.ComplexDynamics.ExternalLimits.Defs

public section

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

theorem shifted_limit {a b : ℕ → ℂ} {g H : ℂ → ℂ} {x : ℂ}
    (he : ∀ᶠ n in atTop, rescale g (a n) (b n) = H (externalPoint g (a n)))
    (hx : Tendsto (fun n => externalPoint g (a n)) atTop (𝓝 x)) (hh : ContinuousAt H x) :
    Tendsto (fun n => rescale g (a n) (b n)) atTop (𝓝 (H x)) := by
  -- BEGIN PROOF
  exact (hh.tendsto.comp hx).congr' (he.mono (fun _ hn ↦ hn.symm))
  -- END PROOF

end LeanLibrary.ExternalLimits
