module

public import LeanLibrary.ComplexDynamics.PhysicalSideBounds.Supply

/-! PhysicalSideBounds — Single. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalSideBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.CanonicalRays LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorPolygon LeanLibrary.SquaringPolygon LeanLibrary.ExteriorSheets
open LeanLibrary.PeriodExtension LeanLibrary.LiftDifferentials LeanLibrary.KoenigsGerms
open LeanLibrary.StabilizedBranches LeanLibrary.SheetGerms LeanLibrary.RegularPullbacks
open LeanLibrary.StraightenedOrbits LeanLibrary.SatellitePlanes
variable {x y z c e M L a b : ℂ} {f g G u v U V B R : ℂ → ℂ}
variable {Φ A : ℂ ≃ₜ ℂ} {N p j n m : ℕ} {W : Set ℂ}

open LeanLibrary.PhysicalInversion

open LeanLibrary.SchlichtDiskBounds LeanLibrary.LayerDistortion LeanLibrary.PeriodTiles
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.SheetRayFormula
variable {θ ω t s d l r : ℝ} {D : ℂ → ℂ}

open LeanLibrary.ExteriorPiece
variable {a₁ a₂ η : ℝ} {K : Set ℂ}

open LeanLibrary.SideRectangles

variable {T S : ℂ → ℂ}
variable {b₀ : Bool} {i : Family e p M V G}

theorem supply (hc : c ∈ mandelbrotSet) (hg : ExteriorChart e G)
    (hw : 0 < ω) (hh : ω ≤ 1/2)
    (hv : Linear ((quadraticMap c)^[j]) y a u v) (hl : Complex.exp L = a)
    (hs : Sheet c j L v (chamber Φ G) id m (physical Φ A i))
    (hb : Bornology.IsBounded (A '' domain i))
    (he : MapsTo (external c θ ω) (strip η) (chamber Φ G)) :
    Supply η (marking Φ G ∘ external c θ ω) (A ∘ branch i)
      (physical Φ A i ∘ external c θ ω) (A '' domain i) := by
  refine ⟨hb,(hs.injective (injOn_id _)).comp (external_injective hc hw hh) he,?_,?_⟩
  · intro w hz
    rw [← range_eq hg]
    exact ⟨_,he hz,rfl⟩
  intro x t d l h hd hℓ hm hu
  obtain ⟨B,hB,hk⟩ := h.sheet hc hw hh hv hl hs (he.mono_left hu)
  refine ⟨variationBound B x t,interiorDisk B x t,⟨variationBound_pos h.positive hB |>.le,?_⟩,
    variationBound_square h.positive hB,measurableSet_ball,?_⟩
  · intro w z ζ ξ hw' hz
    have h₁ := SideRectangles.near hd hℓ hm hw'.1
    have h₂ := SideRectangles.near hd hℓ hm hz.1
    rw [Function.comp_apply,Function.comp_apply,ExteriorPiece.trace i h.positive hB hk h₁ hw',
      ExteriorPiece.trace i h.positive hB hk h₂ hz,variationBound,mul_div_cancel_right₀ _ h.positive.ne']
    exact ExteriorPiece.local_bound h.positive hB h₂ h₁
  · have hh' := covered_by h hB hk
    rw [image_image] at hh'
    exact hh'.trans (image_mono h.large)

theorem one (h : Supply η T S D W) (hp : Piece x t (rect x d l))
    (hd : 0 < d) (hl : 0 < l) (he : d+l = 5*t/8) (hs : rect x d l ⊆ strip η) :
    ∃ r, Control T S (rect x d l) t r ∧ r^2 ≤ constant*area W := by
  obtain ⟨r,E,hr,he,_,hh⟩ := h.local_bound hp hd hl he hs
  have hw : E ⊆ W := hh.trans (image_subset_iff.mpr (h.into.mono_left hs))
  exact ⟨r,hr,he.trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono h.bounded.measure_lt_top.ne (MeasureTheory.measure_mono hw))
    constant_pos.le)⟩

end LeanLibrary.PhysicalSideBounds
