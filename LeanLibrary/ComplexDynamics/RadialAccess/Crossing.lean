module

public import LeanLibrary.ComplexDynamics.RadialAccess.Defs

public section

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

theorem approach_intersects {u v z : ℂ} {b δ : ℝ} {A : Set ℂ} (ha : IsPreconnected A)
    (hi : A ⊆ unitBall) (hc : u ∈ closure A) (hz : z ∈ A) (hd : z ∉ ball u δ)
    (hu : u ∈ ball v b) (hb : closedBall v b ⊆ ball u δ) :
    (A ∩ capArc v b).Nonempty := by
  -- BEGIN PROOF
  obtain ⟨a, haA, hab⟩ : (A ∩ ball v b).Nonempty :=
    (closure_inter_open_nonempty_iff isOpen_ball).mp ⟨u, hc, hu⟩
  have hbz : b < dist z v := lt_of_not_ge fun h => hd (hb (mem_closedBall.mpr h))
  have hf : Continuous (fun w : ℂ => dist w v) := continuous_id.dist continuous_const
  have hbmem : b ∈ Icc (dist a v) (dist z v) := ⟨(mem_ball.mp hab).le, hbz.le⟩
  obtain ⟨w, hw, hwd⟩ := ha.intermediate_value haA hz hf.continuousOn hbmem
  exact ⟨w, hw, hi hw, mem_sphere.mpr hwd⟩
  -- END PROOF

end LeanLibrary.RadialAccess
