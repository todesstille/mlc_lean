module

public import LeanLibrary.ComplexDynamics.RayOrder.Defs

public section

namespace LeanLibrary.RayOrder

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

theorem edge_ratio {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hn : u ≠ v) :
    Complex.exp (edgeLog u v 1 - edgeLog v u 1) = -(u/v) := by
  -- BEGIN PROOF
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have hden : 1 - v / u ≠ 0 := by
    intro he
    have hvu := (div_eq_iff hu₀).mp (sub_eq_zero.mp he).symm
    exact hn (by simpa only [one_mul] using hvu.symm)
  rw [Complex.exp_sub, (normalized_edge hu hv hn).identity,
    (normalized_edge hv hu hn.symm).identity, edgeFactor, edgeFactor,
    (radius_ends u).2.1, (radius_ends v).2.1]
  apply (div_eq_iff hden).mpr
  field_simp
  ring
  -- END PROOF

end LeanLibrary.RayOrder
