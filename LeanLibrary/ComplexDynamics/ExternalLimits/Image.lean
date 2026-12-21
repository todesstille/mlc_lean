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

theorem shifted_values {c : ℂ} {g H L : ℂ → ℂ} {T : ℝ} {a : ℕ → ℂ}
    (h : ExteriorChart c g) (hj : CollarMap T (transport g H))
    (hd : Doubling T (transport g H) L) (ha : Approach a)
    (ho : ∀ᶠ n in atTop, H (externalPoint g (a n)) ∈ outside c) :
    ∀ᶠ n in atTop, rescale g (a n) (relativeShift L (a n)) = H (externalPoint g (a n)) := by
  -- BEGIN PROOF
  have hn : ∀ᶠ n in atTop, depth (a n) < T := ha.limit.eventually (gt_mem_nhds hj.positive)
  filter_upwards [ho, hn] with n hnout hnsize
  exact rescale_shift h hd ⟨ha.domain n, hnsize⟩ hnout
  -- END PROOF

end LeanLibrary.ExternalLimits
