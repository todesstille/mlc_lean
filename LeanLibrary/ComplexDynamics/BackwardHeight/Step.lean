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

theorem height_step {w : ℝ → ℝ} {s D B t : ℝ} {n : ℕ}
    (h : ∀ a : ℝ, 0 < a → a ≤ s → w (D*a)+1/2 ≤ w a)
    (ht : 0 < t ∧ t ≤ s ∧ D*t ∈ Icc (s/D^n) (D*(s/D^n)))
    (hi : ∀ a ∈ Icc (s/D^n) (D*(s/D^n)), B+(n:ℝ)/2 ≤ w a) :
    B+((n+1:ℕ):ℝ)/2 ≤ w t := by
  -- BEGIN PROOF
  have hs := h t ht.1 ht.2.1
  have hb := hi (D * t) ht.2.2
  push_cast
  linarith
  -- END PROOF

end LeanLibrary.BackwardHeight
