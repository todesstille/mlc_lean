module

public import LeanLibrary.ComplexDynamics.BasinApproximants.Defs

public section

namespace LeanLibrary.BasinApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk

theorem radical_safe {c : ℂ} {F : ℂ → ℂ} (h : HighApprox c F)
    (he : ∀ G : ℂ → ℂ, ∀ z ∈ puncturedBall, G z ^ 2 = scaledRadicand c F z →
      quadraticMap c (highPoint c G z) = highPoint c F (radiusStep c z))
    (hm : ∀ z ∈ puncturedBall, highPoint c F (radiusStep c z) ≠ c) :
    ∀ z ∈ unitBall, scaledRadicand c F z ≠ 0 := by
  -- BEGIN PROOF
  intro z hz
  by_cases hn : z = 0
  · subst z
    simpa [scaledRadicand, radiusStep] using (real_start_ne h.start).1
  · have hp : z ∈ puncturedBall := ⟨hz, fun hs => hn (mem_singleton_iff.mp hs)⟩
    intro hzero
    have hq := he (fun _ => 0) z hp (by simp [hzero])
    exact hm z hp (by simpa [highPoint] using hq.symm)
  -- END PROOF

end LeanLibrary.BasinApproximants
