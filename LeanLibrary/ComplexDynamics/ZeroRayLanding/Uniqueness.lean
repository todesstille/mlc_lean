module

public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Defs

public section

namespace LeanLibrary.ZeroRayLanding

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness
open LeanLibrary.RayQuadrant
open LeanLibrary.PeriodicLanding
open LeanLibrary.RayReturn

theorem fixed_right_unique {b v c : ℂ} (hb : 1/2 < b.re) (hv : 1/2 < v.re)
    (hf : quadraticMap c b = b) (hg : quadraticMap c v = v) : b = v := by
  -- BEGIN PROOF
  have he : (b - v) * (b + v - 1) = 0 := by
    change b ^ 2 + c = b at hf
    change v ^ 2 + c = v at hg
    linear_combination hf - hg
  have hn : b + v - 1 ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.zero_re] at hr
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)
  -- END PROOF

end LeanLibrary.ZeroRayLanding
