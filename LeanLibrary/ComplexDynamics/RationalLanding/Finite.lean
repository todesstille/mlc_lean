module

public import LeanLibrary.ComplexDynamics.RationalLanding.Defs

public section

namespace LeanLibrary.RationalLanding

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

theorem finite_coincidence {c : ℂ} {m n : ℕ}
    (hne : (quadraticPoly c).polyIterate m ≠ (quadraticPoly c).polyIterate n) :
    {x : ℂ | (quadraticMap c)^[m] x = (quadraticMap c)^[n] x}.Finite := by
  -- BEGIN PROOF
  refine (Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr hne)).subset ?_
  intro x hx
  change (quadraticMap c)^[m] x = (quadraticMap c)^[n] x at hx
  change ((quadraticPoly c).polyIterate m - (quadraticPoly c).polyIterate n).eval x = 0
  rw [Polynomial.eval_sub, Polynomial.eval_polyIterate, Polynomial.eval_polyIterate,
    eval_quadraticPoly_eq_quadraticMap]
  exact sub_eq_zero.mpr hx
  -- END PROOF

end LeanLibrary.RationalLanding
