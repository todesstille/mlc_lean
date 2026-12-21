module

public import LeanLibrary.ComplexDynamics.OuterBands.Defs

public section

namespace LeanLibrary.OuterBands

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates

theorem band_within {K U : Set ℂ} {f : ℂ → ℂ} {r : ℝ} (h : OuterMap K f)
    (hb : outerBand r ⊆ puncturedBall) (he : ∀ z ∈ invDomain U, ‖f z‖ ≤ r) :
    MapsTo (outerPoint K f) (outerBand r) U := by
  -- BEGIN PROOF
  intro z hz
  by_contra hn
  have hi : (outerPoint K f z)⁻¹ ∈ invDomain U :=
    Or.inr (by simpa only [inv_inv] using hn)
  have hc : outerCoord f (outerPoint K f z) = z := (point_spec h (hb hz)).2
  have hle : ‖outerCoord f (outerPoint K f z)‖ ≤ r := he _ hi
  rw [hc] at hle
  exact (not_lt_of_ge hle) hz.1
  -- END PROOF

end LeanLibrary.OuterBands
