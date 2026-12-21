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

theorem distinct_access {E : ℂ → ℂ} {u w x y : ℂ} (h : RadialLimit E u y) (hn : y ≠ x)
    (he : RadialLimit E w x) : u ≠ w := by
  -- BEGIN PROOF
  intro huw
  subst w
  exact hn (tendsto_nhds_unique h he)
  -- END PROOF

end LeanLibrary.NonDividingAccess
