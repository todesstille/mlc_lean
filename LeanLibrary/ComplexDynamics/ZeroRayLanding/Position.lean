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

theorem lower_fixed {b c : ℂ} (hc : 0 < c.im) (hl : b.im ≤ 0) (hf : quadraticMap c b = b) :
    b.im < 0 ∧ 1/2 < b.re := by
  -- BEGIN PROOF
  have he := congrArg Complex.im hf
  simp only [quadraticMap_def, pow_two, Complex.add_im, Complex.mul_im] at he
  have him : b.im < 0 := by
    refine lt_of_le_of_ne hl ?_
    intro hz
    rw [hz] at he
    linarith
  refine ⟨him, lt_of_not_ge fun hre => ?_⟩
  have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - 2 * b.re by linarith) hl
  nlinarith
  -- END PROOF

end LeanLibrary.ZeroRayLanding
