module

public import LeanLibrary.ComplexDynamics.SectorComponents.Defs

public section

namespace LeanLibrary.SectorComponents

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

theorem sector_split {g : ℂ → ℂ} {c x u v : ℂ} {d : ℝ} (h : LandingPair c g x u v)
    (hd : angularWidth u v d) :
    offPair g u v x = raySector g x u v ∪ raySector g x v u := by
  -- BEGIN PROOF
  rw [reverse_sector (g := g) (x := x) (u := u) (v := v)]
  ext y
  constructor
  · intro hy
    obtain ⟨hl, hh⟩ := width_scale hd
    rcases sector_options h hd hy with he | he
    · exact Or.inr ⟨hy, he.symm ▸ hl⟩
    · exact Or.inl ⟨hy, he.symm ▸ sub_neg.mpr hh⟩
  · rintro (hy | hy)
    · exact hy.1
    · exact hy.1
  -- END PROOF

end LeanLibrary.SectorComponents
