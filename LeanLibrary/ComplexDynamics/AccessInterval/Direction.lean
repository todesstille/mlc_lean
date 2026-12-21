module

public import LeanLibrary.ComplexDynamics.AccessInterval.Defs

public section

namespace LeanLibrary.AccessInterval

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
open LeanLibrary.CircularDistance
open LeanLibrary.ShortAngularOrder
open LeanLibrary.FullPrimaryPortrait

theorem lifted_direction {g : ℂ → ℂ} {c x v : ℂ} {a : ℝ}
    (hu : RayEnd c g (direction a) x) (hv : RayEnd c g v x) (hx : x ≠ 0) :
    direction (liftedAccess g x a v) = v := by
  -- BEGIN PROOF
  let L := logTip g x v - logTip g x (direction a)
  have he : Complex.exp L = v / direction a := by
    dsimp only [L]
    rw [Complex.exp_sub, lift_exp hv hx, lift_exp hu hx]
    exact mul_div_mul_left _ _ (mul_ne_zero (by norm_num) hx)
  have hRe : L.re = 0 := by
    apply Real.exp_injective
    rw [← Complex.norm_exp, he, norm_div, hv.unit, hu.unit, div_one, Real.exp_zero]
  have hL : L = (L.im : ℂ) * I := by
    have h := Complex.re_add_im L
    rw [hRe, Complex.ofReal_zero, zero_add] at h
    exact h.symm
  have hθ : liftedAccess g x a v - a = -(L.im / (2 * Real.pi)) := by
    simp only [liftedAccess, L, Complex.sub_im, angularLift, turn, logTip]
    ring
  have harg : -(↑(-(L.im / (2 * Real.pi))) : ℂ) * (2 * (Real.pi : ℂ) * I) = L := by
    calc
      _ = (L.im : ℂ) * I := by
        push_cast
        have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp
      _ = L := hL.symm
  have hratio := angle_ratio (liftedAccess g x a v) a
  rw [hθ] at hratio
  change Complex.exp (-(↑(-(L.im / (2 * Real.pi))) : ℂ) * (2 * (Real.pi : ℂ) * I)) =
    direction (liftedAccess g x a v) / direction a at hratio
  rw [harg, he] at hratio
  have hu' : direction a ≠ 0 := norm_ne_zero_iff.mp (by rw [hu.unit]; exact one_ne_zero)
  exact (div_left_inj₀ hu').mp hratio.symm
  -- END PROOF

end LeanLibrary.AccessInterval
