module

public import LeanLibrary.ComplexDynamics.DirectMotion.Defs

public section

namespace LeanLibrary.DirectMotion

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

theorem motion_end {H : ℂ → ℂ} {F : unitInterval × ℂ → ℂ} (h : Motion H F) :
    Continuous H ∧ Injective H := by
  -- BEGIN PROOF
  rw [← funext h.finish]
  exact ⟨h.continuous.comp (continuous_const.prodMk continuous_id), h.injective 1⟩
  -- END PROOF

end LeanLibrary.DirectMotion
