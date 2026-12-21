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

theorem right_preimage_unique {c w z v : ℂ} (hv : 0 < v.re) (hz : 0 < z.re)
    (hf : quadraticMap c v = w) (hg : quadraticMap c z = w) : v = z := by
  -- BEGIN PROOF
  have he := hf.trans hg.symm
  simp only [quadraticMap_def] at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel he) with h | h
  · exact h
  · rw [h, Complex.neg_re] at hv
    linarith
  -- END PROOF

end LeanLibrary.ZeroRayLanding
