module

public import LeanLibrary.ComplexDynamics.DirectMotion.Defs

public section

namespace LeanLibrary.DirectMotion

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

theorem path_nonzero {H : ℂ → ℂ} {F : unitInterval × ℂ → ℂ} (h : Motion H F)
    (p : unitInterval × puncturedPlane) : quotientPath F p ≠ 0 := by
  -- BEGIN PROOF
  have hn : (p.2 : ℂ) ≠ 0 := p.2.property
  exact div_ne_zero (sub_ne_zero.mpr ((h.injective p.1).ne hn)) hn
  -- END PROOF

end LeanLibrary.DirectMotion
