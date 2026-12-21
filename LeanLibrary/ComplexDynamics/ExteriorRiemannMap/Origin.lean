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

theorem inner_zero {K : Set ℂ} {f : ℂ → ℂ} (h : OuterMap K f) :
    innerParam K f 0 = 0 := by
  -- BEGIN PROOF
  have he : invFunOn f (invDomain K) (f 0) = 0 :=
    h.normalized.bijOn.injOn.leftInvOn_invFunOn h.normalized.base_mem
  simpa only [innerParam, h.normalized.map_base] using he
  -- END PROOF

end LeanLibrary.ExteriorRiemannMap
