module

public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Defs

public section

namespace LeanLibrary.MovingFixedPoint

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier

theorem local_fixed {g : Family} {a z : ℂ} (ha : AnalyticAt ℂ (uncurry g) (a,z))
    (hf : g a z = z) (hd : deriv (g a) z ≠ 1) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b a ∧ b a = z ∧ ∀ᶠ t in 𝓝 a, g t (b t) = b t := by
  -- BEGIN PROOF
  let H (w : ℂ × ℂ) := g w.1 w.2 - w.2
  have hH : AnalyticAt ℂ H (a, z) := ha.fun_sub analyticAt_snd
  have hzero : H (a, z) = 0 := sub_eq_zero.mpr hf
  have hderiv : HasDerivAt (fun w => H (a, w)) (deriv (g a) z - 1) z :=
    ha.curry_right.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_id' z)
  have hpartial : deriv (fun w => H (a, w)) z ≠ 0 :=
    hderiv.deriv.symm ▸ sub_ne_zero.mpr hd
  obtain ⟨b, hb, hbz, hfixed, _⟩ := hH.exists_analyticAt_eventually_eq_zero_iff hzero hpartial
  exact ⟨b, hb, hbz, hfixed.mono fun t ht => sub_eq_zero.mp ht⟩
  -- END PROOF

end LeanLibrary.MovingFixedPoint
