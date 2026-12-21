module

public import LeanLibrary.ComplexDynamics.Beltrami.Principal
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Approximation with the same distortion bound and a common support disk. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

open scoped Convolution Pointwise

theorem Data.approximate (d : Data μ k R) :
    ∃ ν : ℕ → ℂ → ℂ, (∀ n, ContDiff ℝ 1 (ν n)) ∧ (∀ n z, ‖ν n z‖ ≤ (k:ℝ)) ∧
      (∀ n, support (ν n) ⊆ closedBall 0 (R+1)) ∧
      ∀ᵐ z ∂volume, Tendsto (fun n => ν n z) atTop (𝓝 (μ z)) := by
  classical
  let f (z : ℂ) := if z ∈ closedBall (0:ℂ) R ∧ ‖μ z‖ ≤ k then μ z else 0
  have he : f =ᵐ[volume] μ := by
    filter_upwards [d.bound, d.outside] with z hb ho
    by_cases hz : z ∈ closedBall (0:ℂ) R
    · exact ite_eq_left ⟨hz,hb⟩
    · exact (ite_eq_right (fun h => hz h.1)).trans (ho hz).symm
  have hb (z : ℂ) : ‖f z‖ ≤ k := by
    unfold f
    split
    · exact ‹_ ∧ _›.2
    · simp
  have hs : support f ⊆ closedBall 0 R := by
    intro z hz
    by_contra hn
    exact hz (ite_eq_right fun h => hn h.1)
  let φ : ℕ → ContDiffBump (0:ℂ) := ContDiffBump.shrinking (show (0:ℝ) < 1 by norm_num)
  let g (n : ℕ) := (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f
  have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking (show (0:ℝ) < 1 by norm_num)
  have hi := memLp_one_iff_integrable.mp ((d.mem 1).ae_eq he.symm)
  have hl : TendstoInMeasure volume g atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (p:=2) (by norm_num)
      (tendsto_eLpNorm_normed_convolution_sub (by norm_num) ht ((d.mem 2).ae_eq he.symm))
  obtain ⟨s,_,hl'⟩ := hl.exists_seq_tendsto_ae
  refine ⟨g ∘ s, fun n => ?_, fun n => (φ (s n)).norm_normed_convolution_le hb,?_,?_⟩
  · exact (φ (s n)).hasCompactSupport_normed.contDiff_convolution_left (n:=1)
      _ (φ (s n)).contDiff_normed hi.locallyIntegrable
  · intro n z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := support_convolution_subset
      (f:=(φ (s n)).normed volume) (g:=f) (μ:=volume) (ContinuousLinearMap.lsmul ℝ ℝ) hz
    rw [(φ (s n)).support_normed_eq, mem_ball_zero_iff] at hx
    have hr : (φ (s n)).rOut ≤ 1 := by
      simp only [φ,ContDiffBump.rOut_shrinking]
      exact div_le_self (by norm_num) (by simp)
    rw [mem_closedBall_zero_iff,add_comm R]
    exact (norm_add_le x y).trans (add_le_add (hx.le.trans hr) (mem_closedBall_zero_iff.mp (hs hy)))
  · filter_upwards [he,hl'] with z hz ht'
    rw [← hz]
    exact ht'

end LeanLibrary.Beltrami
