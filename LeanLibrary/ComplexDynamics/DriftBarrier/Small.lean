module

public import LeanLibrary.ComplexDynamics.DriftBarrier.Defs

public section

namespace LeanLibrary.DriftBarrier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet
open LeanLibrary.UniformPetalDrift

theorem fixed_small {q : ℕ} {s : ℝ} (hq : 0 < q) (hh : (q:ℝ)^2*s ≤ q+(1+s)/16) :
    s < 4 := by
  -- BEGIN PROOF
  by_contra! h
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : 0 ≤ s := by linarith
  have hsq : (q : ℝ) ≤ (q : ℝ)^2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hsq hs
  have hdiff := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hq')
  nlinarith
  -- END PROOF

end LeanLibrary.DriftBarrier
