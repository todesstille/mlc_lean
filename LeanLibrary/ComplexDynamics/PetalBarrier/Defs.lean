module

public import LeanLibrary.ComplexDynamics.DriftBarrier.Result

@[expose] public section
noncomputable section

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

def petalScore (q : ℕ) (A : ℂ) (K t : ℝ) (v : ℂ) :=
  let w := petalMonomial q A v
  max (w.re - K*‖w‖^2) (t-4*‖w‖)

structure ScoreBarrier (F : ℂ → ℂ) (H : ℂ → ℝ) : Prop where
  continuous : Continuous H
  wall : ∀ v, H v = 0 → H (F v) < 0
  fixed : ∀ v, F v = v → 0 ≤ H v → v = 0

end LeanLibrary.PetalBarrier
