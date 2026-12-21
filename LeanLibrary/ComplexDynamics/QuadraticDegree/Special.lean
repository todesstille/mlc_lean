module

public import LeanLibrary.ComplexDynamics.QuadraticDegree.Defs

public section

namespace LeanLibrary.QuadraticDegree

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
open LeanLibrary.ExteriorSector
open LeanLibrary.SectorCoordinates
open LeanLibrary.SectorComponents
open LeanLibrary.SectorFrontier
open LeanLibrary.SectorPartition
open LeanLibrary.CyclicSectors
open LeanLibrary.UnitFractionOrbit LeanLibrary.SignedRayPortrait LeanLibrary.LiftedPortrait
open LeanLibrary.UnitFractionSectors
open LeanLibrary.SignedPrimaryLimb LeanLibrary.CanonicalFixedMarks LeanLibrary.CanonicalRays
open LeanLibrary.MarkedPrimaryLimb LeanLibrary.RayPersistence
open LeanLibrary.PrimarySectorTheorem
open LeanLibrary.SectorCuts
open LeanLibrary.CriticalCut
open LeanLibrary.QuadraticPreimage
open LeanLibrary.ConformalPullback

theorem return_special {c : ℂ} {f : ℂ → ℂ} {U V : Set ℂ}
    (h : ConformalOn f U ((quadraticMap c) ⁻¹' V)) (hc : c ∈ V) :
    ∃! z, z ∈ U ∧ (quadraticMap c ∘ f) z = c := by
  -- BEGIN PROOF
  have hzero : quadraticMap c 0 = c := by simp [quadraticMap]
  have hpre : (0 : ℂ) ∈ (quadraticMap c) ⁻¹' V := mem_preimage.mpr (hzero.symm ▸ hc)
  obtain ⟨z, hz, hfz⟩ := h.bijective.surjOn hpre
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · rw [comp_apply, hfz, hzero]
  · rintro w ⟨hw, he⟩
    have hs : f w ^ 2 = 0 := by
      simpa only [comp_apply, quadraticMap, add_eq_right] using he
    exact h.bijective.injOn hw hz ((eq_zero_of_pow_eq_zero hs).trans hfz.symm)
  -- END PROOF

end LeanLibrary.QuadraticDegree
