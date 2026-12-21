module

public import LeanLibrary.ComplexDynamics.SafeCaps.Result

@[expose] public section
noncomputable section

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

def capGraph (T : Set (ℂ × ℝ)) (C : Set ℂ) : Set (ℂ × ℝ) :=
  (C ×ˢ Icc (0:ℝ) 1) ∩ (fun p : ℂ × ℝ => (p.2:ℂ)*p.1) ⁻¹' frontier (capUnion T)

end LeanLibrary.RadialSection
