module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Normalized maps on the Inou–Shishikura domain

We use the domain of Cheraghi–Shishikura, *Satellite renormalization of
quadratic polynomials*, §2.1 (arXiv:1509.07843). For the second derivative
estimate we can forget the quasiconformal extension of the normalizer.
Consequently `analyticClass` is an enlargement of the literature class.
-/

@[expose] public section

namespace LeanLibrary.InouShishikura

open Set

/-- The cubic model with critical value `-4/27`. -/
def model (z : ℂ) : ℂ := z * (1 + z) ^ 2

/-- The rational map used in the definition of the normalization domain. -/
noncomputable def L (z : ℂ) : ℂ := -4 * z / (1 + z) ^ 2

/-- Closed ellipse in §2.1. The decimal literals denote exact rationals. -/
def ellipse : Set ℂ :=
  {z | ((z.re + 0.18) / 1.24) ^ 2 + (z.im / 1.04) ^ 2 ≤ 1}

/-- The image of the exterior on the sphere. The extra point is `L(∞) = 0`. -/
noncomputable def domainV : Set ℂ := insert 0 (L '' ellipseᶜ)

/-- The analytic conditions on a change of coordinates at zero. -/
structure IsNormalizer (φ : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ φ domainV
  injOn : InjOn φ domainV
  map_zero : φ 0 = 0
  deriv_zero : deriv φ 0 = 1

/-- Write the defining equation on the source. Values of `h` off `φ '' domainV`
are immaterial. This formulation avoids any choice of inverse in the proof. -/
noncomputable def analyticClass : Set (ℂ → ℂ) :=
  {h | ∃ φ, IsNormalizer φ ∧ EqOn (h ∘ φ) model domainV}

/-- Import a representation by the inverse normalizing map on its image. -/
theorem mem_analyticClass_of_invFunOn {h φ : ℂ → ℂ} (hφ : IsNormalizer φ)
    (heq : ∀ y ∈ φ '' domainV, h y = model (Function.invFunOn φ domainV y)) :
    h ∈ analyticClass := by
  refine ⟨φ, hφ, ?_⟩
  intro z hz
  change h (φ z) = model z
  rw [heq _ (mem_image_of_mem φ hz), hφ.injOn.leftInvOn_invFunOn hz]

end LeanLibrary.InouShishikura
