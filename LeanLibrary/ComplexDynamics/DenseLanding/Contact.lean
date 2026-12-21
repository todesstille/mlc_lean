module

public import LeanLibrary.ComplexDynamics.DenseLanding.Defs

public section

namespace LeanLibrary.DenseLanding

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates
open LeanLibrary.OuterBands
open MeasureTheory
open scoped ENNReal
open LeanLibrary.VanishingBandArea
open LeanLibrary.CircularCuts
open LeanLibrary.ShortOuterCuts
open LeanLibrary.RadialOscillation
open LeanLibrary.OutwardCaps
open LeanLibrary.RadialProbe
open LeanLibrary.RadialAccess
open LeanLibrary.DecreasingContinua
open LeanLibrary.ExteriorApproaches

theorem nearby_touch {K W : Set ℂ} {z : ℂ} (hk : IsCompact K) (hz : z ∈ frontier K)
    (ho : IsOpen W) (hw : z ∈ W) :
    ∃ a y : ℂ, y ∈ K ∩ W ∧ 0 < dist y a ∧ ball a (dist y a) ⊆ Kᶜ := by
  -- BEGIN PROOF
  have hzK : z ∈ K := hk.isClosed.closure_eq ▸ frontier_subset_closure hz
  have hzout : z ∈ closure Kᶜ := frontier_subset_closure (by rwa [frontier_compl])
  obtain ⟨r, hr, hW⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hw)
  obtain ⟨a, haK, ha⟩ : (Kᶜ ∩ ball z (r/2)).Nonempty :=
    (closure_inter_open_nonempty_iff isOpen_ball).mp ⟨z, hzout, mem_ball_self (half_pos hr)⟩
  have hf : Continuous (fun w : ℂ => dist w a) := continuous_id.dist continuous_const
  obtain ⟨y, hy, hmin⟩ := hk.exists_isMinOn ⟨z, hzK⟩ hf.continuousOn
  have hyz : dist y z < r := by
    have hle := isMinOn_iff.mp hmin z hzK
    rw [dist_comm z a] at hle
    linarith [dist_triangle y a z, mem_ball.mp ha]
  refine ⟨a, y, ⟨hy, hW (mem_ball.mpr hyz)⟩, dist_pos.mpr (fun he => haK (he ▸ hy)), ?_⟩
  intro w hwB hwK
  exact (not_lt_of_ge (isMinOn_iff.mp hmin w hwK)) (mem_ball.mp hwB)
  -- END PROOF

end LeanLibrary.DenseLanding
