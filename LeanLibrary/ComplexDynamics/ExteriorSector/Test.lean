module

public import LeanLibrary.ComplexDynamics.ExteriorSector.Defs

public section

namespace LeanLibrary.ExteriorSector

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
open LeanLibrary.SectorProbe
open LeanLibrary.SectorBound
open LeanLibrary.TurnFactorization
open LeanLibrary.SectorDoubling
open LeanLibrary.OrientedSectors
open LeanLibrary.SmallSectorOpposite
open LeanLibrary.ExternalCoordinate
open LeanLibrary.SectorBiholomorphism
open LeanLibrary.RayOrder

theorem rational_test {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ}
    (h : LandingPair c g x (direction a) (direction b)) (ha : a < b) :
    ∃ t ∈ Ioo a b, ∃ y, x ≠ y ∧ RayEnd c g (direction t) y := by
  -- BEGIN PROOF
  obtain ⟨t, ht⟩ := exists_between ha
  have he : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b := isOpen_Ioo.mem_nhds ht
  obtain ⟨q, hq, y, hxy, hr⟩ := other_landing_near h.left.chart h.parameter h.orbit he
  exact ⟨(q : ℝ), hq, y, hxy, hr⟩
  -- END PROOF

end LeanLibrary.ExteriorSector
