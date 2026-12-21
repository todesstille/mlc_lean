module

public import LeanLibrary.ComplexDynamics.UniformPetalDrift.Defs

public section

namespace LeanLibrary.UniformPetalDrift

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

theorem sum_estimates {q : ℕ} {u z w t : ℂ}
    (ht : ‖u-z-(q:ℂ)^2*t‖ ≤ (1/16:ℝ)*‖t‖)
    (hz : ‖z-q*w‖ ≤ (1/16:ℝ)*‖w‖) :
    ‖u-((q:ℂ)^2*t+q*w)‖ ≤ (‖w‖+‖t‖)/16 := by
  -- BEGIN PROOF
  have he : u - ((q : ℂ)^2 * t + q * w) = (u - z - (q : ℂ)^2 * t) + (z - q * w) := by
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  linarith
  -- END PROOF

end LeanLibrary.UniformPetalDrift
