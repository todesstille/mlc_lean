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

theorem drift_small {q : ℕ} {t : ℝ} {W V : ℂ} (h : Drifts q t W V) (hb : t*‖W‖ ≤ 4) :
    ‖V - ((1-(q:ℂ)^2*(t:ℂ))*W - (q:ℂ))‖ ≤ 1/2 := by
  -- BEGIN PROOF
  exact h.trans (by linarith [hb])
  -- END PROOF

end LeanLibrary.DriftBarrier
