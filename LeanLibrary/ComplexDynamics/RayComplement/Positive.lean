module

public import LeanLibrary.ComplexDynamics.RayComplement.Defs

public section

namespace LeanLibrary.RayComplement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift

theorem ratio_nearby {g : ℂ → ℂ} {c u x y : ℂ} (h : RayEnd c g u x) (hy : y ∈ offRay g u x)
    (hc : Continuous (rayDifference g u x y)) :
    ∀ᶠ z in 𝓝 y, ∀ s, 0 < (rayDifference g u x z s / rayDifference g u x y s).re := by
  -- BEGIN PROOF
  obtain ⟨s₀, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hc.norm.continuousOn
  have hpos : 0 < ‖rayDifference g u x y s₀‖ := norm_pos_iff.mpr (hy s₀)
  filter_upwards [ball_mem_nhds y hpos] with z hz
  intro s
  have hle := isMinOn_univ_iff.mp hmin s
  have hrad : ‖radiusArg u s‖ ≤ 1 := (radius_norm h.unit s).trans_le s.property.2
  have hdiff : rayDifference g u x z s - rayDifference g u x y s =
      radiusArg u s * (y - z) := by
    unfold rayDifference
    ring
  have hnorm : ‖rayDifference g u x z s / rayDifference g u x y s - 1‖ < 1 := by
    rw [div_sub_one (hy s), hdiff, norm_div, norm_mul, div_lt_one (norm_pos_iff.mpr (hy s))]
    have hdist : ‖y - z‖ < ‖rayDifference g u x y s₀‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact mem_ball.mp hz
    exact (mul_le_of_le_one_left (norm_nonneg _) hrad).trans_lt (hdist.trans_le hle)
  have habs := (Complex.abs_re_le_norm
    (rayDifference g u x z s / rayDifference g u x y s - 1)).trans_lt hnorm
  rw [Complex.sub_re, Complex.one_re] at habs
  linarith [(abs_lt.mp habs).1]
  -- END PROOF

end LeanLibrary.RayComplement
