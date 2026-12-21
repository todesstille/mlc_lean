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

theorem score_crossing {γ : ℝ → ℂ} {H : ℂ → ℝ} {a s : ℝ}
    (hc : ContinuousOn γ (Ioi 0)) (hh : Continuous H) (ha : 0 < a) (hle : a ≤ s)
    (hl : H (γ a) ≤ 0) (hr : 0 < H (γ s)) : ∃ b ∈ Icc a s, H (γ b) = 0 := by
  -- BEGIN PROOF
  have hcomp : ContinuousOn (fun t => H (γ t)) (Icc a s) :=
    hh.comp_continuousOn (hc.mono fun _ hx => ha.trans_le hx.1)
  exact intermediate_value_Icc hle hcomp ⟨hl, hr.le⟩
  -- END PROOF

end LeanLibrary.ArcBarrier
