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

theorem param_nonzero {K : Set ℂ} {f : ℂ → ℂ} (h : OuterMap K f)
    {z : ℂ} (hz : z ∈ puncturedBall) : innerParam K f z ≠ 0 := by
  -- BEGIN PROOF
  have h0 : (0 : ℂ) ∈ unitBall := mem_ball_self zero_lt_one
  intro he
  have hz0 := (inner_conformal h).bijective.injOn hz.1 h0 (he.trans (inner_zero h).symm)
  exact hz.2 (mem_singleton_iff.mpr hz0)
  -- END PROOF

end LeanLibrary.OuterCoordinates
