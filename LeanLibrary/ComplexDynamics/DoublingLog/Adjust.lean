module

public import LeanLibrary.ComplexDynamics.DoublingLog.Defs

public section

namespace LeanLibrary.DoublingLog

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

theorem adjust_log {T : ℝ} {b : ℂ} {L j : ℂ → ℂ}
    (hc : ContinuousOn L (collar T)) (he : ∀ z ∈ collar T, Complex.exp (L z) = j z / z)
    (hb : Complex.exp b = 1) (hd : ∀ z ∈ collar (T/2), defect L z = b) :
    Doubling T j (fun z => L z + b) := by
  -- BEGIN PROOF
  refine ⟨hc.add continuousOn_const, ?_, ?_⟩
  · intro z hz
    rw [Complex.exp_add, he z hz, hb, mul_one]
  · intro z hz
    have hh := hd z hz
    unfold defect at hh
    linear_combination hh
  -- END PROOF

end LeanLibrary.DoublingLog
