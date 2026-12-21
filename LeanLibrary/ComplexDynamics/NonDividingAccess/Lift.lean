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

theorem arc_lift {u : ℂ} {a : ℝ} (hu : ‖u‖ = 1) (hn : u ≠ direction a) :
    ∃ b ∈ Ioo a (a+1), direction b = u := by
  -- BEGIN PROOF
  obtain ⟨t, ht⟩ := polar_direction hu
  obtain ⟨b, hb, he⟩ := lift_angle t a
  have hdir := he.trans ht
  have hab : a < b := lt_of_le_of_ne hb.1 (fun h => hn (h ▸ hdir.symm))
  exact ⟨b, ⟨hab, hb.2⟩, hdir⟩
  -- END PROOF

end LeanLibrary.NonDividingAccess
