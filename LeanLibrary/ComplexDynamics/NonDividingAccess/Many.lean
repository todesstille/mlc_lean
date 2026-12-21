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

theorem nonempty_punctured {K : Set ℂ} (h : FullContinuum K) (x : ℂ) : (K \ {x}).Nonempty := by
  -- BEGIN PROOF
  by_cases hx : x = 0
  · subst x
    obtain ⟨z, hz, hn⟩ := h.other
    exact ⟨z, hz, fun he => hn (mem_singleton_iff.mp he)⟩
  · exact ⟨0, h.zero, fun he => hx (mem_singleton_iff.mp he).symm⟩
  -- END PROOF

end LeanLibrary.NonDividingAccess
