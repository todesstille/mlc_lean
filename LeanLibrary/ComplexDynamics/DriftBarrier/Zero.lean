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

theorem zero_shift {q : ℕ} {W V : ℂ} (hq : 0 < q) (h : Drifts q 0 W V) :
    V.re + 1/2 ≤ W.re := by
  -- BEGIN PROOF
  have hnorm : ‖V - (W - (q : ℂ))‖ ≤ 1 / 16 := by
    simpa [Drifts] using h
  have hre := (Complex.re_le_norm (V - (W - (q : ℂ)))).trans hnorm
  simp only [Complex.sub_re, Complex.natCast_re] at hre
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  linarith
  -- END PROOF

end LeanLibrary.DriftBarrier
