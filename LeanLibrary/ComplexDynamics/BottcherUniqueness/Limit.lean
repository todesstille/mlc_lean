module

public import LeanLibrary.ComplexDynamics.BottcherUniqueness.Defs

public section

namespace LeanLibrary.BottcherUniqueness

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding

theorem series_agree_near {f g : ℂ → ℂ}
    (hb : ∀ n : ℕ, ∀ z ∈ seedDisk, ‖f z - g z‖ ≤ neighborBound n) :
    f =ᶠ[𝓝 0] g := by
  -- BEGIN PROOF
  have hs : seedDisk ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (by norm_num)
  filter_upwards [hs] with z hz
  have hn := ge_of_tendsto geometric_zero (Eventually.of_forall fun n => hb n z hz)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  -- END PROOF

end LeanLibrary.BottcherUniqueness
