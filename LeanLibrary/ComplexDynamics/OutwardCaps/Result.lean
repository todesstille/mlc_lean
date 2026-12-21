module

public import LeanLibrary.ComplexDynamics.OutwardCaps.Point
public import LeanLibrary.ComplexDynamics.OutwardCaps.Strict
public import LeanLibrary.ComplexDynamics.OutwardCaps.Location
public import LeanLibrary.ComplexDynamics.OutwardCaps.Band
public import LeanLibrary.ComplexDynamics.OutwardCaps.Chord
public import LeanLibrary.ComplexDynamics.OutwardCaps.Radial

public section
noncomputable section

namespace LeanLibrary.OutwardCaps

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

theorem radial_arc_unique {u v : ℂ} {b r s : ℝ} (hc : OuterCap v b)
    (hu : ‖u‖ = 1) (hr : r ∈ Ioc (0:ℝ) 1) (hs : s ∈ Ioc (0:ℝ) 1)
    (ha : (r:ℂ)*u ∈ sphere v b) (hb : (s:ℂ)*u ∈ sphere v b) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · have hh := cap_radial_order hc hu hr.1 h hs.2 (sphere_subset_closedBall ha)
    exact ((mem_ball.mp hh).ne (mem_sphere.mp hb)).elim
  · exact h
  · have hh := cap_radial_order hc hu hs.1 h hr.2 (sphere_subset_closedBall hb)
    exact ((mem_ball.mp hh).ne (mem_sphere.mp ha)).elim

end LeanLibrary.OutwardCaps
