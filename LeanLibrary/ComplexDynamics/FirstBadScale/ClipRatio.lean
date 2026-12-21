module

public import LeanLibrary.ComplexDynamics.FirstBadScale.Defs

public section

namespace LeanLibrary.FirstBadScale

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding

theorem clip_ratio {a s : ℝ} (ha : 0 < a) (hs : a ≤ s) :
    a ≤ min (2*a) s ∧ min (2*a) s ≤ 2*a := by
  -- BEGIN PROOF
  exact ⟨le_min (by linarith) hs, min_le_left _ _⟩
  -- END PROOF

end LeanLibrary.FirstBadScale
