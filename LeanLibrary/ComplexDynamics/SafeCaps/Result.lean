module

public import LeanLibrary.ComplexDynamics.SafeCaps.Away
public import LeanLibrary.ComplexDynamics.SafeCaps.Witness
public import LeanLibrary.ComplexDynamics.SafeCaps.Choice
public import LeanLibrary.ComplexDynamics.SafeCaps.Compact
public import LeanLibrary.ComplexDynamics.SafeCaps.Closed

public section
noncomputable section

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

theorem cover_by_caps {K C W : Set ℂ} {f : ℂ → ℂ} {x : ℂ} {r : ℝ}
    (h : OuterMap K f) (ho : IsOpen W) (hi : K \ {x} ⊆ W) (hr : r < 1)
    (hk : IsCompact C) (hu : ∀ u ∈ C, ‖u‖ = 1)
    (hn : ∀ u ∈ C, ¬ RadialLimit (outerPoint K f) u x) :
    ∃ T ⊆ capFamily (outerPoint K f) W r, T.Finite ∧ C ⊆ capUnion T := by
  apply finite_caps hk
  intro u hc
  obtain ⟨ε,he,hf⟩ := radial_failure (hn u hc)
  obtain ⟨s,_,hs,hm⟩ := band_away h ho hi (half_pos he)
  obtain ⟨y,hy,hc'⟩ := bad_probe h (hu u hc) he (sub_pos.mpr (max_lt hr hs)) hf
  exact choose_cap (hu u hc) hm hy hc'

end LeanLibrary.SafeCaps
