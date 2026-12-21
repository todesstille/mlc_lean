module

public import LeanLibrary.ComplexDynamics.ExteriorRiemannMap.Conformal
public import LeanLibrary.ComplexDynamics.ExteriorRiemannMap.Inverse
public import LeanLibrary.ComplexDynamics.ExteriorRiemannMap.Reflection
public import LeanLibrary.ComplexDynamics.ExteriorRiemannMap.Normalize
public import LeanLibrary.ComplexDynamics.ExteriorRiemannMap.Origin
public import LeanLibrary.ComplexDynamics.ExteriorRiemannMap.Odd

public section
noncomputable section

namespace LeanLibrary.ExteriorRiemannMap

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback

variable {K : Set ℂ} {f : ℂ → ℂ}

theorem outer_map_exists (h : FullContinuum K) : ∃ f, OuterMap K f := by
  obtain ⟨ho,hs⟩ := inv_simple h
  obtain ⟨f,hf⟩ := TauCeti.exists_isNormalizedRiemannMapOn ho hs (domain_proper h)
    (show (0 : ℂ) ∈ invDomain K from Or.inl rfl)
  exact ⟨f,h,hf⟩

theorem inner_conformal (h : OuterMap K f) :
    ConformalOn (innerParam K f) unitBall (invDomain K) :=
  param_conformal (riemann_conformal h)

theorem outer_odd (h : OuterMap K f) (hs : SymmetricSet K)
    {w : ℂ} (hw : w ∈ puncturedBall) : outerPoint K f (-w) = -outerPoint K f w := by
  have ho := (inv_simple h.continuum).1
  have hi := inv_symmetric hs
  have he := (normalize_negative ho hi h.normalized).eqOn h.normalized ho
  have hf : ∀ z ∈ invDomain K, f (-z) = -f z := by
    intro z hz
    have hg : -f (-z) = f z := he hz
    simpa using congrArg Neg.neg hg
  unfold outerPoint
  rw [param_odd h hi hf hw.1,inv_neg]

end LeanLibrary.ExteriorRiemannMap
