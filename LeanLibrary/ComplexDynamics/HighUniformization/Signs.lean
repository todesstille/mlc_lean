module

public import LeanLibrary.ComplexDynamics.HighUniformization.Defs

public section

namespace LeanLibrary.HighUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity

theorem both_preimages {c z w : ℂ} {g : ℂ → ℂ} (h : HighSeries c g) (hz : z ∈ puncturedBall)
    (he : highPoint c g (radiusStep c z) = quadraticMap c w) :
    w ∈ highPoint c g '' puncturedBall := by
  -- BEGIN PROOF
  have hq := (high_equation (mem_singleton_iff.not.mp hz.2) (h.equation z hz.1)).trans he
  rw [quadraticMap, quadraticMap, add_left_inj] at hq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with heq | hneg
  · exact ⟨z, hz, heq⟩
  · refine ⟨-z, negative_domain hz, ?_⟩
    rw [negative_high h hz, hneg, neg_neg]
  -- END PROOF

end LeanLibrary.HighUniformization
