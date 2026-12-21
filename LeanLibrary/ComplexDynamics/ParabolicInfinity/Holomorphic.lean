module

public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Defs

public section

namespace LeanLibrary.ParabolicInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

theorem transit_analytic {A z : ℂ} (ha : A ≠ 0) (hz : z ≠ 0) : AnalyticAt ℂ (invertAt A) z := by
  -- BEGIN PROOF
  have hm : AnalyticAt ℂ (fun x : ℂ => A*x) z := analyticAt_const.fun_mul analyticAt_id
  exact (hm.inv (mul_ne_zero ha hz)).neg
  -- END PROOF

end LeanLibrary.ParabolicInfinity
