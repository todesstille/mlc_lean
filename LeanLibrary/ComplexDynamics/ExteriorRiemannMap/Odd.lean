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

theorem param_odd {K : Set ℂ} {f : ℂ → ℂ} (h : OuterMap K f)
    (hi : SymmetricSet (invDomain K)) (hf : ∀ z ∈ invDomain K, f (-z) = -f z)
    {w : ℂ} (hw : w ∈ unitBall) : innerParam K f (-w) = -innerParam K f w := by
  -- BEGIN PROOF
  obtain ⟨z, hz, rfl⟩ := h.normalized.bijOn.surjOn hw
  have hnz := (hi z).mpr hz
  have hleft := h.normalized.bijOn.injOn.leftInvOn_invFunOn
  unfold innerParam
  rw [← hf z hz, hleft hnz, hleft hz]
  -- END PROOF

end LeanLibrary.ExteriorRiemannMap
