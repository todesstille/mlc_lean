module

public import LeanLibrary.ComplexDynamics.ArcBarrier.Defs

public section

namespace LeanLibrary.ArcBarrier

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
open LeanLibrary.MovingBarrier
open LeanLibrary.RayBarrier

theorem score_start {γ : ℝ → ℂ} {H : ℂ → ℝ} {s D : ℝ} (hd : 1 < D) (hs : 0 < s)
    (hi : ∀ t ∈ Icc s (D*s), 0 < H (γ t)) : 0 < H (γ s) := by
  -- BEGIN PROOF
  have hle : s ≤ D * s := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hd.le hs.le
  exact hi s ⟨le_rfl, hle⟩
  -- END PROOF

end LeanLibrary.ArcBarrier
