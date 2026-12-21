module

public import LeanLibrary.ComplexDynamics.SectorPartition.Defs

public section

namespace LeanLibrary.SectorPartition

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

theorem sector_indicator {g : ℂ → ℂ} {c x u v y : ℂ} {d : ℝ} (h : LandingPair c g x u v)
    (hd : angularWidth u v d) (hy : y ∈ offPair g u v x)
    [Decidable (y ∈ raySector g x u v)] :
    separation g u v x y = 2*Real.pi*(d - if y ∈ raySector g x u v then 1 else 0) := by
  -- BEGIN PROOF
  obtain ⟨hl, hu⟩ := width_scale hd
  rcases sector_options h hd hy with he | he
  · have hn : y ∉ raySector g x u v := by
      intro hm
      exact hl.not_gt (he ▸ hm.2)
    simpa [hn] using he
  · have hm : y ∈ raySector g x u v := ⟨hy, he.symm ▸ sub_neg.mpr hu⟩
    rw [he, ite_eq_left hm]
    ring
  -- END PROOF

end LeanLibrary.SectorPartition
