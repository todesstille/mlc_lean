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

theorem score_threshold {δ : ℝ} (hd : 0 < δ) : ∃ K : ℝ, 0 < K ∧ 1 < K*δ := by
  -- BEGIN PROOF
  refine ⟨2 / δ, div_pos (by norm_num) hd, ?_⟩
  rw [div_mul_cancel₀ _ hd.ne']
  norm_num
  -- END PROOF

end LeanLibrary.PetalBarrier
