module

public import LeanLibrary.ComplexDynamics.FatouStrip.Defs

public section

namespace LeanLibrary.FatouStrip

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain

theorem band_geometry (W : ℝ) : IsOpen (band W) ∧ IsPreconnected (band W) := by
  -- BEGIN PROOF
  have hlo : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hhi : IsOpen {w : ℂ | w.re < W} := isOpen_lt continuous_re continuous_const
  exact ⟨hlo.inter hhi, ((convex_halfSpace_re_gt 0).inter
    (convex_halfSpace_re_lt W)).isPreconnected⟩
  -- END PROOF

end LeanLibrary.FatouStrip
