module

public import LeanLibrary.ComplexDynamics.RadialSection.Defs

public section

namespace LeanLibrary.RadialSection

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
open LeanLibrary.DenseLanding
open LeanLibrary.SafeCaps

theorem cap_graph_point {T : Set (ℂ × ℝ)} {E : ℂ → ℂ} {W : Set ℂ} {r : ℝ} {u : ℂ}
    (hi : T ⊆ capFamily E W r) (ht : T.Finite) (ho : IsOpen (capUnion T))
    (hu : ‖u‖ = 1) (hm : u ∈ capUnion T)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hz : (s:ℂ)*u ∈ frontier (capUnion T)) :
    r < s ∧ s < 1 ∧ E ((s:ℂ)*u) ∈ W := by
  -- BEGIN PROOF
  have hn : (s:ℂ)*u ∉ capUnion T := fun hmem => hz.2 (ho.interior_eq.symm ▸ hmem)
  have hs1 : s < 1 := by
    refine lt_of_le_of_ne hs.2 ?_
    intro he
    subst s
    exact hn (by simpa only [Complex.ofReal_one, one_mul] using hm)
  obtain ⟨p, hp, hc⟩ := cap_closure ht (frontier_subset_closure hz)
  have hnorm : ‖(s:ℂ)*u‖ = s := by
    rw [norm_mul, hu, mul_one, Complex.norm_of_nonneg hs.1]
  have hsp : (s:ℂ)*u ∈ sphere p.1 p.2 := by
    refine mem_sphere.mpr (le_antisymm (mem_closedBall.mp hc) (le_of_not_gt ?_))
    intro hb
    exact hn (Set.mem_iUnion₂.mpr ⟨p, hp, mem_ball.mpr hb⟩)
  obtain ⟨_, hr, hW⟩ := hi hp
  have hrs : r < ‖(s:ℂ)*u‖ := hr hc
  exact ⟨hnorm ▸ hrs, hs1, hW ⟨mem_ball_zero_iff.mpr (hnorm.trans_lt hs1), hsp⟩⟩
  -- END PROOF

end LeanLibrary.RadialSection
