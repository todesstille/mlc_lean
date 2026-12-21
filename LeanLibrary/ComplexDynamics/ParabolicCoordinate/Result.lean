module

public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Projection
public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Conjugacy
public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Analytic
public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Decay
public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.HalfPlane
public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Open
public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Local
public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Pullback
public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Inside
public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Witness

public section
noncomputable section

namespace LeanLibrary.ParabolicCoordinate

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics

variable {h : ℂ → ℂ} {R : ℝ} {Φ : ℂ → ℂ}

theorem straight_exists (hh : h ∈ baseClass) : ∃ R Φ, Straight h R Φ := by
  apply half_plane_coordinate
  · intro w hw
    obtain ⟨hn,ht,hs,_⟩ := small_transit hh hw
    exact (infinity_analytic hh hn ht hs).differentiableAt.differentiableWithinAt
  · intro w hw
    obtain ⟨_,ht,hs,hb⟩ := small_transit hh hw
    exact infinity_decay hh (lt_trans (by norm_num [outerRadius]) hw) ht hs hb

theorem coordinate_at_zero (hh : h ∈ baseClass) (hs : Straight h R Φ) :
    IsAbelFatouCoordOn h (Φ ∘ transit h) (attracting h R) := by
  have hr : 0 < R := lt_trans (by norm_num [outerRadius]) hs.large
  have hi : Injective (transit h) := (show LeftInverse (transit h) (transit h) from
    transit_involution hh).injective
  exact pull_abel hs.abel (attracting_open hh hr) (attracting_analytic hh hr) hi
    (infinity_conjugacy hh)

theorem parabolic_petal (hh : h ∈ baseClass) :
    ∃ R Φ, outerRadius < R ∧ IsAbelFatouCoordOn h Φ (attracting h R) ∧
      (attracting h R).Nonempty := by
  obtain ⟨r,φ,hs⟩ := straight_exists hh
  exact ⟨r,φ ∘ transit h,hs.large,coordinate_at_zero hh hs,attracting_nonempty hh r⟩

end LeanLibrary.ParabolicCoordinate
