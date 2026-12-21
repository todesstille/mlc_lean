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

theorem interior_connected {S E : Set ℂ} (he : IsConnected (S ∩ E))
    (hw : ∀ U V : Set ℂ, IsOpen U → IsOpen V → S ⊆ U ∪ V → S ∩ (U ∩ V) = ∅ →
      (S ∩ U).Nonempty → (S ∩ E ∩ U).Nonempty) : IsConnected S := by
  -- BEGIN PROOF
  refine ⟨he.nonempty.mono inter_subset_left, ?_⟩
  intro U V hU hV hcover hneU hneV
  by_contra hnone
  have hempty := Set.not_nonempty_iff_eq_empty.mp hnone
  have hleft := hw U V hU hV hcover hempty hneU
  have hright := hw V U hV hU (by rwa [union_comm V U]) (by rwa [inter_comm V U]) hneV
  obtain ⟨z, hz, hzUV⟩ := he.isPreconnected U V hU hV (inter_subset_left.trans hcover) hleft hright
  exact hnone ⟨z, hz.1, hzUV⟩
  -- END PROOF

end LeanLibrary.SectorComponents
