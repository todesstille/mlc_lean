module

public import LeanLibrary.ComplexDynamics.SectorBiholomorphism.Defs

public section

namespace LeanLibrary.SectorBiholomorphism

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

theorem sector_preimages {g : ℂ → ℂ} {c x u v y : ℂ} (h : LandingPair c g x u v)
    (hy : quadraticMap c y ∈ raySector g (quadraticMap c x) (u^2) (v^2)) :
    y ∈ raySector g x u v ∨ -y ∈ raySector g x u v := by
  -- BEGIN PROOF
  have k := next_pair h
  obtain ⟨hl, hr⟩ := (double_domain h k y).mp hy.1
  have he := hy.2
  rw [double_separation h k hl hr] at he
  by_cases hn : separation g u v x y < 0
  · exact Or.inl ⟨hl, hn⟩
  · exact Or.inr ⟨hr, by linarith [le_of_not_gt hn]⟩
  -- END PROOF

end LeanLibrary.SectorBiholomorphism
