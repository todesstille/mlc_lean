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

theorem barrier_exit {F : ℂ → ℂ} {H : ℂ → ℝ} {γ : ℝ → ℂ} {D b : ℝ}
    (hf : ScoreBarrier F H) (he : follows F γ D) (hb : 0 < b)
    (hz : H (γ b) = 0) (hi : 0 < H (γ (D*b))) : False := by
  -- BEGIN PROOF
  have hw := hf.wall (γ b) hz
  rw [he b hb] at hw
  exact hi.not_ge hw.le
  -- END PROOF

end LeanLibrary.ArcBarrier
