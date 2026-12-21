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

theorem shifts_of_approach {T : ℝ} {j L : ℂ → ℂ} {a : ℕ → ℂ} (h : CollarMap T j) (hd : Doubling T j L)
    (ha : Approach a) : containedShifts (fun n => relativeShift L (a n)) := by
  -- BEGIN PROOF
  obtain ⟨S, hS, hsub, hm⟩ := shift_range h hd
  refine ⟨S, hS, hsub, ?_⟩
  have ht : ∀ᶠ n in atTop, depth (a n) < T / 2 :=
    ha.limit.eventually (gt_mem_nhds (half_pos h.positive))
  exact ht.mono (fun n hn ↦ hm (show a n ∈ collar (T / 2) from ⟨ha.domain n, hn⟩))
  -- END PROOF

end LeanLibrary.ExternalLimits
