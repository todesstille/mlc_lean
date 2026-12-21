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

theorem riemann_conformal {K : Set ℂ} {f : ℂ → ℂ} (h : OuterMap K f) :
    ConformalOn f (invDomain K) unitBall := by
  -- BEGIN PROOF
  have ho := (inv_simple h.continuum).1
  have ha := h.normalized.differentiableOn.analyticOnNhd ho
  refine ⟨ho, isOpen_ball, ha, ?_, h.normalized.bijOn⟩
  intro z hz
  exact (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (ha z hz)).mp
    ⟨invDomain K, ho.mem_nhds hz, h.normalized.bijOn.injOn⟩
  -- END PROOF

end LeanLibrary.ExteriorRiemannMap
