module

public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Defs

public section

namespace LeanLibrary.FixedPointSplitting

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

theorem make_source {h : ℂ → ℂ} {l : ℂ} (hh : h ∈ baseClass) (hn : l ≠ 0)
    (hm : l⁻¹ ∈ ball (1 : ℂ) (radius/2))
    (hl : ‖l-1‖ ≤ 2 * ‖l⁻¹-1‖) (hu : ‖l⁻¹-1‖ ≤ 2 * ‖l-1‖) :
    SourceData h l := by
  -- BEGIN PROOF
  have hi := slope_inverse hh
  have hcenter := (slope_analytic (base_data hh)).2
  have hm' : l⁻¹ ∈ ball (slopeMap h 0) (radius/2) := by
    rwa [hcenter]
  have hr : source h l ∈ ball (0 : ℂ) radius := hi.maps hm'
  have hv : slopeMap h (source h l) = l⁻¹ := hi.right hm'
  have ha : AnalyticAt ℂ (fun z : ℂ => z⁻¹) l := analyticAt_id.inv hn
  have h0 : (0 : ℂ) ∈ closedBall 0 radius :=
    mem_closedBall_self (by norm_num [radius])
  obtain ⟨hlo, hup⟩ := hi.secants 0 h0 (source h l) (ball_subset_closedBall hr)
  rw [hv, hcenter, sub_zero] at hlo hup
  refine ⟨hr, hv, (hi.analytic _ hm').comp ha, ?_, ?_⟩
  · linarith
  · linarith [norm_nonneg (l - 1)]
  -- END PROOF

end LeanLibrary.FixedPointSplitting
