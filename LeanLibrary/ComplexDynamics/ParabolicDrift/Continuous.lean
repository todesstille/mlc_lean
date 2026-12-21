module

public import LeanLibrary.ComplexDynamics.ParabolicDrift.Defs

public section

namespace LeanLibrary.ParabolicDrift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure

theorem factor_continuous {h : ℂ → ℂ} {a : ℂ} {ν : ℕ} (hn : 0 < ν) (hc : ContinuousAt h a) :
    ContinuousAt (petalFactor a ν h) a ∧ petalFactor a ν h a = 1 := by
  -- BEGIN PROOF
  unfold petalFactor
  refine ⟨?_, by simp [zero_pow hn.ne']⟩
  exact continuousAt_const.add (((continuousAt_id.sub continuousAt_const).pow ν).mul hc)
  -- END PROOF

end LeanLibrary.ParabolicDrift
