module

public import LeanLibrary.ComplexDynamics.SecondMultiplier.Defs

public section

namespace LeanLibrary.SecondMultiplier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting

theorem quadratic_derivative {f g : ℂ → ℂ} {a D : ℂ} {C : ℝ}
    (hd : HasDerivAt g D a) (he : ∀ᶠ z in 𝓝 a, ‖f z - g z‖ ≤ C * ‖z-a‖^2) :
    HasDerivAt f D a := by
  -- BEGIN PROOF
  have ha : f a - g a = 0 := by
    have hh := he.self_of_nhds
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero] at hh
    exact norm_le_zero_iff.mp hh
  have hb : (fun z => f z - g z) =O[𝓝 a] (fun z => ‖z-a‖^2) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [he] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖z-a‖)] using hz
  have hc := hb.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub a (by decide : 1 < 2))
  have hz : HasDerivAt (fun z => f z - g z) 0 a := by
    apply hasDerivAt_iff_isLittleO.mpr
    simpa only [ha, sub_zero, smul_zero] using hc
  have hf : (fun z => (f z - g z) + g z) = f := funext fun z => sub_add_cancel _ _
  have hsum : HasDerivAt (fun z => (f z - g z) + g z) (0 + D) a := hz.add hd
  rwa [hf, zero_add] at hsum
  -- END PROOF

end LeanLibrary.SecondMultiplier
