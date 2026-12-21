module

public import LeanLibrary.ComplexDynamics.ExteriorRiemannMap.Defs

public section

namespace LeanLibrary.ExteriorRiemannMap

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback

theorem param_conformal {K : Set ℂ} {f : ℂ → ℂ} (h : ConformalOn f (invDomain K) unitBall) :
    ConformalOn (innerParam K f) unitBall (invDomain K) := by
  -- BEGIN PROOF
  have ha : AnalyticOnNhd ℂ (innerParam K f) unitBall := conformal_inverse h
  have hb : BijOn (innerParam K f) unitBall (invDomain K) :=
    BijOn.symm h.bijective.invOn_invFunOn.symm h.bijective
  exact ⟨h.target, h.source, ha,
    fun z hz => deriv_ne_zero_of_injOn ha.differentiableOn h.target hb.injOn hz, hb⟩
  -- END PROOF

end LeanLibrary.ExteriorRiemannMap
