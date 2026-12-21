module

public import LeanLibrary.ComplexDynamics.SafeCaps.Defs

public section

namespace LeanLibrary.SafeCaps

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

theorem finite_caps {C : Set ℂ} {E : ℂ → ℂ} {W : Set ℂ} {r : ℝ}
    (hk : IsCompact C) (h : ∀ u ∈ C, ∃ p ∈ capFamily E W r, u ∈ ball p.1 p.2) :
    ∃ T ⊆ capFamily E W r, T.Finite ∧ C ⊆ capUnion T := by
  -- BEGIN PROOF
  exact hk.elim_finite_subcover_image (c := fun p : ℂ × ℝ => ball p.1 p.2)
    (fun _ _ => isOpen_ball) (by
      intro u hu
      obtain ⟨p, hp, hup⟩ := h u hu
      exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, hup⟩⟩)
  -- END PROOF

end LeanLibrary.SafeCaps
