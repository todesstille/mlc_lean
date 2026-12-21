module

public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Defs

public section

namespace LeanLibrary.ExteriorRescaling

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

theorem rescale_analytic {c z : ℂ} {g : ℂ → ℂ} (h : ExternalSeries c g)
    (hm : MapsTo (rescaledArg z) rightPlane puncturedBall) :
    AnalyticOnNhd ℂ (rescale g z) rightPlane := by
  -- BEGIN PROOF
  intro w hw
  have ha : AnalyticAt ℂ (fun u : ℂ => 1-u) w := analyticAt_const.fun_sub analyticAt_id
  have hb : AnalyticAt ℂ (rescaledArg z) w :=
    (analyticAt_const (v := z)).fun_mul
      (((analyticAt_const (v := (depth z : ℂ))).fun_mul ha).cexp)
  exact (analytic_external h _ (hm hw)).comp_of_eq hb rfl
  -- END PROOF

end LeanLibrary.ExteriorRescaling
