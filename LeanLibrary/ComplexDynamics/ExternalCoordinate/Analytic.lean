module

public import LeanLibrary.ComplexDynamics.ExternalCoordinate.Defs

public section

namespace LeanLibrary.ExternalCoordinate

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization

theorem inverse_regular_at {f j : ℂ → ℂ} {U : Set ℂ} {z : ℂ} (ho : IsOpen U) (hz : z ∈ U)
    (ha : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) (hl : LeftInvOn j f U) :
    AnalyticAt ℂ j (f z) ∧ deriv j (f z) ≠ 0 := by
  -- BEGIN PROOF
  have he : j ∘ f =ᶠ[𝓝 z] id :=
    (ho.eventually_mem hz).mono (fun w hw ↦ hl hw)
  have hj : AnalyticAt ℂ j (f z) :=
    (analyticAt_comp_iff_of_deriv_ne_zero ha hd).mp (analyticAt_id.congr he.symm)
  refine ⟨hj, ?_⟩
  have hder : deriv (j ∘ f) z = 1 := he.deriv_eq.trans (deriv_id z)
  intro hzero
  rw [deriv_comp z hj.differentiableAt ha.differentiableAt, hzero, zero_mul] at hder
  exact zero_ne_one hder
  -- END PROOF

end LeanLibrary.ExternalCoordinate
