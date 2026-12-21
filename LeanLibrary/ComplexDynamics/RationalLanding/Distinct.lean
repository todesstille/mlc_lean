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

theorem distinct_iterates (c : ℂ) {m n : ℕ} (hm : m < n) :
    (quadraticPoly c).polyIterate m ≠ (quadraticPoly c).polyIterate n := by
  -- BEGIN PROOF
  intro he
  have hd := congrArg Polynomial.natDegree he
  simp only [Polynomial.natDegree_polyIterate, natDegree_quadraticPoly] at hd
  exact (pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) hm).ne hd
  -- END PROOF

end LeanLibrary.RationalLanding
