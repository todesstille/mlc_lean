module

public import LeanLibrary.ComplexDynamics.RayQuadrant.Defs

public section

namespace LeanLibrary.RayQuadrant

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
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness

theorem positive_real_part {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f unitBall) (h0 : 1 ≤ (f 0).re)
    (hd : ∀ s ∈ Ico (0 : ℝ) 1, (s : ℂ) ∈ unitBall)
    (hn : ∀ s ∈ Ioo (0 : ℝ) 1, (f s).re ≠ 0) :
    ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (f s).re := by
  -- BEGIN PROOF
  have hc : ContinuousOn (fun s : ℝ ↦ (f s).re) (Ico 0 1) :=
    Complex.continuous_re.comp_continuousOn
      (ha.continuousOn.comp Complex.continuous_ofReal.continuousOn hd)
  intro s hs
  by_contra hneg
  have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hz : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hmid := isPreconnected_Ico.intermediate_value hs' hz hc
  obtain ⟨t, ht, he⟩ := hmid
    (show (0 : ℝ) ∈ Icc (f s).re (f (0 : ℝ)).re from ⟨le_of_not_gt hneg, by simpa using zero_le_one.trans h0⟩)
  have ht₀ : t ≠ 0 := by
    intro ht'
    subst t
    simp only [Complex.ofReal_zero] at he
    linarith
  exact hn t ⟨lt_of_le_of_ne ht.1 ht₀.symm, ht.2⟩ he
  -- END PROOF

end LeanLibrary.RayQuadrant
