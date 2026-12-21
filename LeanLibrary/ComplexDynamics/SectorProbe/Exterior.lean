module

public import LeanLibrary.ComplexDynamics.SectorProbe.Defs

public section

namespace LeanLibrary.SectorProbe

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.ExternalInfinity LeanLibrary.ExteriorCollar LeanLibrary.BoundaryParametrization

theorem exterior_angle {g : ℂ → ℂ} {c z : ℂ} (h : ExteriorChart c g) (hz : z ∈ outside c)
    (hp : ∀ w : ℂ, ‖w‖ = 1 → ∃ a, direction a = w) :
    ∃ a t : ℝ, 0 < t ∧ dynRay g (direction a) t = z := by
  -- BEGIN PROOF
  obtain ⟨w, hw, hmap⟩ := h.bijective.surjOn hz
  obtain ⟨u, hu, he⟩ := radius_representation hw
  obtain ⟨a, ha⟩ := hp u hu
  refine ⟨a, depth w, depth_pos hw, ?_⟩
  rwa [dynRay, ha, he]
  -- END PROOF

end LeanLibrary.SectorProbe
