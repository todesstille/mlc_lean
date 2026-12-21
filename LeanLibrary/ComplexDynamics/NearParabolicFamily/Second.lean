module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Defs

public section

namespace LeanLibrary.NearParabolicFamily

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem product_second {f v : ℂ → ℂ} (hv : AnalyticAt ℂ v 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), deriv f z = v z + z * deriv v z) :
    deriv (deriv f) 0 = 2 * deriv v 0 := by
  -- BEGIN PROOF
  have heq : deriv f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ v z + z * deriv v z := he
  rw [heq.deriv_eq, (hv.differentiableAt.hasDerivAt.fun_add
    ((hasDerivAt_id' 0).fun_mul hv.deriv.differentiableAt.hasDerivAt)).deriv]
  ring
  -- END PROOF

end LeanLibrary.NearParabolicFamily
