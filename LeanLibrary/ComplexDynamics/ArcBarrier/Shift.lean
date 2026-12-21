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

theorem translate_follows {c z : ℂ} {n : ℕ} {D : ℝ} {γ : ℝ → ℂ} (he : follows ((quadraticMap c)^[n]) γ D) :
    follows (fun v => (quadraticMap c)^[n] (z+v) - z) (fun t => γ t - z) D := by
  -- BEGIN PROOF
  intro t ht
  change (quadraticMap c)^[n] (z + (γ t - z)) - z = γ (D * t) - z
  rw [add_sub_cancel, he t ht]
  -- END PROOF

end LeanLibrary.ArcBarrier
