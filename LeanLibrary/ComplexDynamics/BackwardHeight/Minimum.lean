module

public import LeanLibrary.ComplexDynamics.BackwardHeight.Defs

public section

namespace LeanLibrary.BackwardHeight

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
open LeanLibrary.ArcBarrier

theorem height_minimum {w : ℝ → ℝ} {D s : ℝ} (hc : ContinuousOn w (Ioi 0)) (hs : 0 < s) :
    ∃ B, ∀ t ∈ Icc s (D*s), B ≤ w t := by
  -- BEGIN PROOF
  have hI : ContinuousOn w (Icc s (D * s)) := hc.mono fun _ ht => hs.trans_le ht.1
  obtain ⟨B, hB⟩ := bddBelow_def.mp (isCompact_Icc.bddBelow_image hI)
  exact ⟨B, fun t ht => hB _ (mem_image_of_mem w ht)⟩
  -- END PROOF

end LeanLibrary.BackwardHeight
