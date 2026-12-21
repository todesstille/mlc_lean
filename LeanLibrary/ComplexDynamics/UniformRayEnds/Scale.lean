module

public import LeanLibrary.ComplexDynamics.UniformRayEnds.Defs

public section

namespace LeanLibrary.UniformRayEnds

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ExternalEscape

theorem doubling_factor {n : ℕ} (hn : 0 < n) : 1 < (2:ℝ)^n := by
  -- BEGIN PROOF
  exact one_lt_pow₀ (by norm_num) hn.ne'
  -- END PROOF

end LeanLibrary.UniformRayEnds
