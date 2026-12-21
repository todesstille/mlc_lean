module

public import LeanLibrary.ComplexDynamics.RootFromRay.Difference
public import LeanLibrary.ComplexDynamics.RootFromRay.Strip
public import LeanLibrary.ComplexDynamics.RootFromRay.Shift
public import LeanLibrary.ComplexDynamics.RootFromRay.Read
public import LeanLibrary.ComplexDynamics.RootFromRay.Real
public import LeanLibrary.ComplexDynamics.RootFromRay.LogOrbit
public import LeanLibrary.ComplexDynamics.RootFromRay.Recover

public section
noncomputable section

namespace LeanLibrary.RootFromRay

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalEscape LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.CanonicalRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ConstantPortrait
open LeanLibrary.DividingFixedPoint LeanLibrary.RootRaySpecialization LeanLibrary.CardioidPortrait
open LeanLibrary.PrimaryRayPeriod LeanLibrary.FixedRayCycle LeanLibrary.FullPrimaryPortrait
open LeanLibrary.ChildRayPortrait LeanLibrary.MarkedRayTransport LeanLibrary.ParabolicLanding
open LeanLibrary.FixedPointAccess LeanLibrary.AnalyticLanding LeanLibrary.PeriodicDirections
open LeanLibrary.FixedPairUniqueness
open LeanLibrary.FixedPairClopen
open LeanLibrary.PrimaryComponent LeanLibrary.UnitFractionOrbit LeanLibrary.SignedRayPortrait LeanLibrary.LiftedPortrait
open LeanLibrary.SatelliteAttachment LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension
open LeanLibrary.PrimaryLimbPortrait
open LeanLibrary.ParabolicAccess LeanLibrary.PeriodicLanding
open LeanLibrary.CanonicalFixedMarks
open LeanLibrary.MarkedPrimaryLimb
open LeanLibrary.SemicircleLift LeanLibrary.ParabolicAngleSum LeanLibrary.ClosedRay LeanLibrary.PrimaryPortrait

variable {p : ℕ} {c d u x y b e : ℂ}

theorem unique_rotation {L M : ℕ → ℂ} (hp : 0 < p)
    (hl : BalancedLog L p u b) (hm : BalancedLog M p u e) : b = e := by
  apply read_rotation hl hm
  apply balanced_shift hp hl.sum hm.sum
  intro i
  apply same_strip
  · rw [Complex.sub_im]; exact hl.width i 0
  · rw [Complex.sub_im]; exact hm.width i 0
  · exact (log_difference hl i).trans (log_difference hm i).symm

theorem unique_parameter (hp : 0 < p) (hu : periodicDirection p u)
    (hc : c ∈ mandelbrotSet) (hd : d ∈ mandelbrotSet)
    (hx : quadraticMap c x = x) (hy : quadraticMap d y = y)
    (hn : ‖2*x‖ = 1) (hk : ‖2*y‖ = 1)
    (hl : landsAt c u x) (hr : landsAt d u y)
    (ha : deriv ((quadraticMap c)^[p]) x = 1) (hb : deriv ((quadraticMap d)^[p]) y = 1) :
    c = d := by
  have hL : RayEnd c (seriesAt c) u x := ⟨chosen_chart hc,hu.1,hl⟩
  have hM : RayEnd d (seriesAt d) u y := ⟨chosen_chart hd,hu.1,hr⟩
  exact recover_fixed_parameter hx hy (unique_rotation hp
    (balanced_orbit hc hx hn hp hu hl ha (tip_real hL hn))
    (balanced_orbit hd hy hk hp hu hr hb (tip_real hM hk)))

end LeanLibrary.RootFromRay
