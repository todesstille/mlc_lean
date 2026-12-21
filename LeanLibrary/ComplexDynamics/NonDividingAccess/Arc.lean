module

public import LeanLibrary.ComplexDynamics.NonDividingAccess.Defs

public section

namespace LeanLibrary.NonDividingAccess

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
open LeanLibrary.RadialSection
open LeanLibrary.ConnectingSection
open LeanLibrary.DynamicalRays LeanLibrary.SectorCoordinates LeanLibrary.SectorProbe LeanLibrary.WindowPullback LeanLibrary.SectorExterior

theorem arc_omitting {a b d : ℝ} (hb : b ∈ Ioo a (a+1)) (hd : d ∈ Ioo a (a+1)) :
    ∃ C : Set ℂ, IsCompact C ∧ IsConnected C ∧ direction b ∈ C ∧ direction d ∈ C ∧
      (∀ w ∈ C, ‖w‖ = 1) ∧ direction a ∉ C := by
  -- BEGIN PROOF
  let J := Icc (min b d) (max b d)
  have hc : Continuous direction := by
    unfold direction
    fun_prop
  have hbJ : b ∈ J := ⟨min_le_left _ _, le_max_left _ _⟩
  have hdJ : d ∈ J := ⟨min_le_right _ _, le_max_right _ _⟩
  refine ⟨direction '' J, isCompact_Icc.image hc,
    (isConnected_Icc (hbJ.1.trans hbJ.2)).image direction hc.continuousOn,
    mem_image_of_mem _ hbJ, mem_image_of_mem _ hdJ, ?_, ?_⟩
  · rintro w ⟨t, _, rfl⟩
    exact direction_norm t
  · rintro ⟨t, ht, he⟩
    have hl := (lt_min hb.1 hd.1).trans_le ht.1
    have hr := ht.2.trans_lt (max_lt hb.2 hd.2)
    obtain ⟨n, hn⟩ := equal_phase_period he
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1 : (n : ℝ) < 1 := by linarith
    have hpos : (0 : ℤ) < n := by exact_mod_cast hn0
    have hlt : n < 1 := by exact_mod_cast hn1
    omega
  -- END PROOF

end LeanLibrary.NonDividingAccess
