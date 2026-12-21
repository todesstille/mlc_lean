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

theorem only_center {q : ℕ} {A v : ℂ} {K t : ℝ}
    (hq : 0 < q) (ha : A ≠ 0) (hk : 0 < K) (ht : 0 < t) (hm : (q:ℝ)^2*t ≤ 1)
    (hv : v ≠ 0) (hd : Drifts q t (petalRecip q A v) (petalRecip q A v)) :
    petalScore q A K t v < 0 := by
  -- BEGIN PROOF
  obtain ⟨hre, hnorm⟩ := fixed_outside hq hd ht hm
  exact (negative_score ha hv).2 ⟨hre.trans hk, hnorm⟩
  -- END PROOF

end LeanLibrary.MovingBarrier
