module

public import LeanLibrary.ComplexDynamics.SectorCuts.Defs

public section

namespace LeanLibrary.SectorCuts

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

theorem pair_angles {g : ℂ → ℂ} {c x u v : ℂ} {d : ℝ} (h : LandingPair c g x u v)
    (hd : angularWidth u v d) :
    ∃ a : ℝ, direction a = u ∧ direction (a+d) = v := by
  -- BEGIN PROOF
  obtain ⟨a, ha⟩ := polar_direction h.left.unit
  refine ⟨a, ha, ?_⟩
  have hw := direction_width (a := a) (b := a + d) (by linarith [hd.1])
    (by linarith [hd.2.1])
  rw [show a + d - a = d by ring, ha] at hw
  have he : u / v = u / direction (a + d) := hd.2.2.trans hw.2.2.symm
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [h.left.unit]; norm_num)
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (by rw [h.right.unit]; norm_num)
  have hn : direction (a + d) ≠ 0 := norm_ne_zero_iff.mp (by rw [direction_norm]; norm_num)
  exact mul_left_cancel₀ hu ((div_eq_div_iff hv hn).mp he)
  -- END PROOF

end LeanLibrary.SectorCuts
