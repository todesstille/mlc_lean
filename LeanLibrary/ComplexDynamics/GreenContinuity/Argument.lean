module

public import LeanLibrary.ComplexDynamics.GreenContinuity.Defs

public section

namespace LeanLibrary.GreenContinuity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError

theorem continuous_of_close {F : ℂ × ℂ → ℝ} {A : ℕ → ℂ × ℂ → ℝ}
    (ha : ∀ n, Continuous (A n))
    (he : ∀ p : ℂ × ℂ, ∀ ε : ℝ, 0 < ε →
      ∃ n, ∀ᶠ q in 𝓝 p, |F q - A n q| < ε) : Continuous F := by
  -- BEGIN PROOF
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := he p (ε / 3) (by linarith)
  have hp := abs_lt.mp hn.self_of_nhds
  have hc := (Metric.tendsto_nhds.mp ((ha n).continuousAt (x := p)).tendsto)
    (ε / 3) (by linarith)
  filter_upwards [hn, hc] with q hq hA
  rw [Real.dist_eq] at hA ⊢
  obtain ⟨hql, hqu⟩ := abs_lt.mp hq
  obtain ⟨hAl, hAu⟩ := abs_lt.mp hA
  exact abs_lt.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
  -- END PROOF

end LeanLibrary.GreenContinuity
