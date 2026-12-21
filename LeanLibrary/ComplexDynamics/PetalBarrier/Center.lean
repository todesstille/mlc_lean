module

public import LeanLibrary.ComplexDynamics.PetalBarrier.Defs

public section

namespace LeanLibrary.PetalBarrier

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
open LeanLibrary.DriftBarrier

theorem score_center {q : ℕ} (hq : 0 < q) (A : ℂ) (K : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < petalScore q A K t 0 := by
  -- BEGIN PROOF
  simpa [petalScore, petalMonomial, zero_pow hq.ne', max_eq_right ht.le] using ht
  -- END PROOF

end LeanLibrary.PetalBarrier
