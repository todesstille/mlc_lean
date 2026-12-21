module

public import LeanLibrary.ComplexDynamics.CompactRayArc.Defs

public section

namespace LeanLibrary.CompactRayArc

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
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays

theorem cusp_in_filled : (1/2 : ℂ) ∈ filled (1/4) := by
  -- BEGIN PROOF
  have hfix : IsFixedPt (quadraticMap (1 / 4)) (1 / 2 : ℂ) := by
    change quadraticMap (1 / 4) (1 / 2 : ℂ) = 1 / 2
    norm_num [quadraticMap_def]
  rw [filled, Polynomial.mem_filledJuliaSet_iff, eval_quadraticPoly_eq_quadraticMap]
  refine (isCompact_singleton (x := (1 / 2 : ℂ))).isBounded.subset ?_
  rintro z ⟨n, rfl⟩
  exact mem_singleton_iff.mpr (hfix.iterate n)
  -- END PROOF

end LeanLibrary.CompactRayArc
