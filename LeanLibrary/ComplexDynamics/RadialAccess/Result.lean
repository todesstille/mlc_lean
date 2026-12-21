module

public import LeanLibrary.ComplexDynamics.RadialAccess.Distance
public import LeanLibrary.ComplexDynamics.RadialAccess.Crossing
public import LeanLibrary.ComplexDynamics.RadialAccess.Estimate
public import LeanLibrary.ComplexDynamics.RadialAccess.Stable
public import LeanLibrary.ComplexDynamics.RadialAccess.Outside

public section
noncomputable section

namespace LeanLibrary.RadialAccess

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

theorem radial_of_approach {K : Set ℂ} {f : ℂ → ℂ} {u y : ℂ} (h : OuterMap K f)
    (hu : ‖u‖ = 1) (hc : OuterApproach (outerPoint K f) u y) :
    RadialLimit (outerPoint K f) u y := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨A,ha,hi,hu',hm⟩ := hc _ (half_pos he)
  obtain ⟨δ,hd,z,hz,hδ⟩ := approach_scale hu hi hu'
  filter_upwards [radial_probe h hu (half_pos he) hd] with t ht
  obtain ⟨v,b,_,hv,hb,hs⟩ := ht
  exact approach_estimate (approach_intersects ha hi hu' hz hδ hv hb) hm hs

end LeanLibrary.RadialAccess
