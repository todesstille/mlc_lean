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

theorem return_regular {c w : ℂ} {f : ℂ → ℂ} {U V : Set ℂ}
    (h : ConformalOn f U ((quadraticMap c) ⁻¹' V)) (hw : w ∈ V) (hn : w ≠ c) :
    ∃ a b, a ≠ b ∧ ∀ z, z ∈ U ∧ (quadraticMap c ∘ f) z = w ↔ z = a ∨ z = b := by
  -- BEGIN PROOF
  obtain ⟨t, ht⟩ := quadratic_onto c w
  have ht₀ : t ≠ 0 := by
    intro he
    simp [he, quadraticMap_def] at ht
    exact hn ht.symm
  have hnt : quadraticMap c (-t) = w := by simpa [quadraticMap_def] using ht
  obtain ⟨a, ha, hfa⟩ := h.bijective.surjOn (show quadraticMap c t ∈ V from ht.symm ▸ hw)
  obtain ⟨b, hb, hfb⟩ := h.bijective.surjOn (show quadraticMap c (-t) ∈ V from hnt.symm ▸ hw)
  refine ⟨a, b, fun he => opposite_tip ht₀ (hfa.symm.trans ((congrArg f he).trans hfb)), ?_⟩
  intro z
  constructor
  · rintro ⟨hz, he⟩
    change quadraticMap c (f z) = w at he
    rcases (quadratic_fiber c (f z) t).mp (he.trans ht.symm) with hzt | hzt
    · exact Or.inl (h.bijective.injOn hz ha (hzt.trans hfa.symm))
    · exact Or.inr (h.bijective.injOn hz hb (hzt.trans hfb.symm))
  · rintro (rfl | rfl)
    · exact ⟨ha, (congrArg (quadraticMap c) hfa).trans ht⟩
    · exact ⟨hb, (congrArg (quadraticMap c) hfb).trans hnt⟩
  -- END PROOF

end LeanLibrary.QuadraticDegree
