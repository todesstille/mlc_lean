module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Defs

public section

namespace LeanLibrary.NearParabolicFamily

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem product_derivative {f v : ℂ → ℂ} (he : ∀ z, z * v z = f z)
    {z : ℂ} (hv : AnalyticAt ℂ v z) :
    deriv f z = v z + z * deriv v z := by
  -- BEGIN PROOF
  rw [← funext he]
  simpa only [one_mul] using ((hasDerivAt_id' z).fun_mul hv.differentiableAt.hasDerivAt).deriv
  -- END PROOF

end LeanLibrary.NearParabolicFamily
