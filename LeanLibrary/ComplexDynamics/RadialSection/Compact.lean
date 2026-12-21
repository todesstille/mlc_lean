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

theorem graph_compact {C : Set ℂ} (hk : IsCompact C) (T : Set (ℂ × ℝ)) : IsCompact (capGraph T C) := by
  -- BEGIN PROOF
  have hc : Continuous (fun p : ℂ × ℝ => (p.2:ℂ)*p.1) :=
    (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
  exact (hk.prod isCompact_Icc).inter_right (isClosed_frontier.preimage hc)
  -- END PROOF

end LeanLibrary.RadialSection
