module

public import LeanLibrary.ComplexDynamics.MovingBarrier.Defs

public section

namespace LeanLibrary.MovingBarrier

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
open LeanLibrary.PetalBarrier

theorem image_of_wall {q : ℕ} {A v y : ℂ} {K t : ℝ}
    (hq : 0 < q) (ha : A ≠ 0) (hk : 0 < K) (ht : 0 < t) (hm : (q:ℝ)^2*t ≤ 1)
    (hv : v ≠ 0) (hy : y ≠ 0) (he : petalScore q A K t v = 0)
    (hd : Drifts q t (petalRecip q A v) (petalRecip q A y)) :
    petalScore q A K t y < 0 := by
  -- BEGIN PROOF
  obtain ⟨hre, hnorm⟩ := nonpositive_score ha hv he.le
  exact (negative_score ha hy).mpr (barrier_image hq hd ht hm hk.le hre hnorm)
  -- END PROOF

end LeanLibrary.MovingBarrier
