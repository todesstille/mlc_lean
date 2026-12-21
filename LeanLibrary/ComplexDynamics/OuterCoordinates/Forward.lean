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

theorem point_outside {K : Set ℂ} {f : ℂ → ℂ} (h : OuterMap K f)
    {z : ℂ} (hz : z ∈ puncturedBall) (hn : innerParam K f z ≠ 0) :
    outerPoint K f z ∈ Kᶜ ∧ outerCoord f (outerPoint K f z) = z := by
  -- BEGIN PROOF
  have hi := (inner_conformal h).bijective.mapsTo hz.1
  refine ⟨hi.resolve_left hn, ?_⟩
  simpa only [outerCoord, outerPoint, innerParam, inv_inv] using
    h.normalized.bijOn.surjOn.rightInvOn_invFunOn hz.1
  -- END PROOF

end LeanLibrary.OuterCoordinates
