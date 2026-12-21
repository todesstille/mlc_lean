module

public import LeanLibrary.ComplexDynamics.ConnectingSection.Defs

public section

namespace LeanLibrary.ConnectingSection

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

theorem graph_connected {G : Set (ℂ × ℝ)} {C : Set ℂ} (hg : IsCompact G) (hc : IsConnected C)
    (hb : BijOn Prod.fst G C) : IsConnected G := by
  -- BEGIN PROOF
  haveI : CompactSpace G := isCompact_iff_compactSpace.mp hg
  let e := hb.equiv Prod.fst
  have he : Continuous e := by
    change Continuous (fun x : G => (⟨x.val.1, hb.mapsTo x.property⟩ : C))
    exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
  let H := he.homeoOfEquivCompactToT2 (f := e)
  exact isConnected_iff_connectedSpace.mpr
    (H.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp hc))
  -- END PROOF

end LeanLibrary.ConnectingSection
