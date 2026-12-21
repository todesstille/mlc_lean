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

theorem position_step {u v : ℂ} {n : ℕ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : direction (position u v) = v/u)
    (hf : direction (position (squareIter n u) (squareIter n v)) = squareIter n v / squareIter n u) :
    angularStep (2^n) (2*Real.pi*position u v)
      (2*Real.pi*position (squareIter n u) (squareIter n v)) := by
  -- BEGIN PROOF
  have hexp : direction (((2 ^ n : ℕ) : ℝ) * position u v) =
      direction (position (squareIter n u) (squareIter n v)) := by
    rw [direction_mul, he, hf]
    exact div_pow _ _ _
  unfold direction at hexp
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  norm_num [Complex.add_im, Complex.mul_im, Complex.mul_re, Nat.cast_pow] at him
  have hr : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hr] at him
  refine ⟨k, ?_⟩
  linear_combination him
  -- END PROOF

end LeanLibrary.CircularDistance
