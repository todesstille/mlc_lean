module

public import LeanLibrary.ComplexDynamics.DistinctLandingDensity.Open
public import LeanLibrary.ComplexDynamics.DistinctLandingDensity.Perturb
public import LeanLibrary.ComplexDynamics.DistinctLandingDensity.Half
public import LeanLibrary.ComplexDynamics.DistinctLandingDensity.Doubled
public import LeanLibrary.ComplexDynamics.DistinctLandingDensity.Access
public import LeanLibrary.ComplexDynamics.DistinctLandingDensity.Select

public section
noncomputable section

namespace LeanLibrary.DistinctLandingDensity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.RayAccumulation LeanLibrary.PrimaryRayPeriod

theorem other_landing_near {P : ℝ → Prop} {g : ℂ → ℂ} {c x : ℂ} {a : ℝ}
    (h : ExteriorChart c g) (hc : c ∈ mandelbrotSet)
    (hx : AvoidsZero c x) (hp : ∀ᶠ t in 𝓝 a, P t) :
    ∃ t : ℚ, P (t : ℝ) ∧ ∃ y, x ≠ y ∧ RayEnd c g (direction t) y := by
  obtain ⟨q,hq⟩ := rational_nearby hp
  obtain ⟨n,r,h₁,h₂,he⟩ := nearby_pair hq
  exact select_other h h₁ h₂ (opposite_after he half_turn) (no_opposite_access h (hx n))
    (fun _ hu => access_after hu hc n)

end LeanLibrary.DistinctLandingDensity
