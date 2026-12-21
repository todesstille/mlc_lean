module

public import LeanLibrary.ComplexDynamics.HighStability.Defs

public section

namespace LeanLibrary.HighStability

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
open LeanLibrary.HighUniformization

theorem high_family_equation {b : ℕ → ℂ} {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {g : ℂ → ℂ} {c z : ℂ}
    (h : ∀ n, HighSeries (b n) (F n)) (hl : SeriesLimit F s g) (hz : z ∈ unitBall)
    (ht : Tendsto (fun n => F (s n) (radiusStep (b (s n)) z)) atTop (𝓝 (g (radiusStep c z))))
    (hb : Tendsto (fun n => scaledParameter (b n)) atTop (𝓝 (scaledParameter c))) :
    g z ^ 2 = scaledRadicand c g z := by
  -- BEGIN PROOF
  have hs : Tendsto (fun n => scaledParameter (b (s n))) atTop (𝓝 (scaledParameter c)) :=
    hb.comp hl.increasing.tendsto_atTop
  have hr := ht.sub (hs.mul_const (z^2))
  refine tendsto_nhds_unique ((hl.limit.tendsto_at hz).pow 2) ?_
  exact hr.congr fun n => ((h (s n)).equation z hz).symm
  -- END PROOF

end LeanLibrary.HighStability
