module

public import LeanLibrary.ComplexDynamics.HighInjectivity.Defs

public section

namespace LeanLibrary.HighInjectivity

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

theorem equal_late {c z w : ℂ} {g : ℂ → ℂ} (hs : smallChart g)
    (hz : z ∈ puncturedBall) (hw : w ∈ puncturedBall)
    (he : ∀ n : ℕ, externalPoint g (highIter c n z) = externalPoint g (highIter c n w)) :
    ∃ n : ℕ, highIter c n z = highIter c n w := by
  -- BEGIN PROOF
  obtain ⟨V, hV, hi⟩ := hs
  have hzV := (high_iter_zero c hz.1).eventually hV
  have hwV := (high_iter_zero c hw.1).eventually hV
  obtain ⟨n, hnz, hnw⟩ := (hzV.and hwV).exists
  exact ⟨n, hi hnz hnw (he n)⟩
  -- END PROOF

end LeanLibrary.HighInjectivity
