module

public import LeanLibrary.ComplexDynamics.OuterCoordinates.Defs

public section

namespace LeanLibrary.OuterCoordinates

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap

theorem outer_analytic {K : Set ℂ} {f : ℂ → ℂ} (h : OuterMap K f)
    (hn : ∀ z ∈ puncturedBall, innerParam K f z ≠ 0) :
    AnalyticOnNhd ℂ (outerPoint K f) puncturedBall := by
  -- BEGIN PROOF
  intro z hz
  exact ((inner_conformal h).analytic z hz.1).inv (hn z hz)
  -- END PROOF

end LeanLibrary.OuterCoordinates
