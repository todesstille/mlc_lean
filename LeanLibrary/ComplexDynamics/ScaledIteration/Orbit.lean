module

public import LeanLibrary.ComplexDynamics.ScaledIteration.Defs

public section

namespace LeanLibrary.ScaledIteration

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

theorem high_orbit {c z : ℂ} {g : ℂ → ℂ} (hg : HighSeries c g)
    (hd : ∀ n : ℕ, highIter c n z ∈ puncturedBall) (n : ℕ) :
    (quadraticMap c)^[n] (highPoint c g z) = highPoint c g (highIter c n z) := by
  -- BEGIN PROOF
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hn : highIter c n z ≠ 0 := fun he => (hd n).2 (mem_singleton_iff.mpr he)
    simpa only [highIter, Function.iterate_succ_apply'] using
      high_equation hn (hg.equation _ (hd n).1)
  -- END PROOF

end LeanLibrary.ScaledIteration
