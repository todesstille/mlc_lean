module

public import LeanLibrary.ComplexDynamics.CircularDistance.Defs

public section

namespace LeanLibrary.CircularDistance

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion
open LeanLibrary.RoomSeparation
open LeanLibrary.SectorFrontier LeanLibrary.DisjointSheets
open LeanLibrary.CutNesting
open LeanLibrary.RoomProjection
open LeanLibrary.FiniteRoomTree
open LeanLibrary.SectorBiholomorphism LeanLibrary.CriticalCut LeanLibrary.SmallSectorOpposite
open LeanLibrary.SemicircleLift
open LeanLibrary.CriticalSide
open LeanLibrary.TransportProjection
open LeanLibrary.ProjectionOrbit
open LeanLibrary.DynamicRoot
open LeanLibrary.ExteriorSector LeanLibrary.SectorCoordinates LeanLibrary.OutsideGap
open LeanLibrary.RayAccumulation LeanLibrary.RayExceptions LeanLibrary.MonotoneExpansion LeanLibrary.OrderedReturn
open LeanLibrary.ExternalEscape

theorem position_unique {a b : ℝ} (ha : a ∈ Ico 0 1) (hb : b ∈ Ico 0 1)
    (he : direction a = direction b) : a = b := by
  -- BEGIN PROOF
  unfold direction at he
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have him := congrArg Complex.im hk
  norm_num [Complex.add_im, Complex.mul_im, Complex.mul_re] at him
  have hmul : (2 * Real.pi) * (b - a - (k : ℝ)) = 0 := by
    linear_combination him
  have heq := (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hlo : (-1 : ℝ) < (k : ℝ) := by linarith [hb.1, ha.2]
  have hhi : (k : ℝ) < 1 := by linarith [ha.1, hb.2]
  have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
  have hhi' : k < 1 := by exact_mod_cast hhi
  have hk0 : k = 0 := by omega
  simp only [hk0, Int.cast_zero, sub_zero] at heq
  exact (sub_eq_zero.mp heq).symm
  -- END PROOF

end LeanLibrary.CircularDistance
