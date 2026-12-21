module

public import LeanLibrary.ComplexDynamics.InvariantScale.Defs

public section

namespace LeanLibrary.InvariantScale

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

theorem shift_square {T : ℝ} {L j : ℂ → ℂ} (h : Doubling T j L)
    {z : ℂ} (hz : z ∈ collar (T/2)) :
    relativeShift L (z^2) = relativeShift L z := by
  -- BEGIN PROOF
  have hn : (depth z : ℂ) ≠ 0 := by exact_mod_cast (depth_pos hz.1).ne'
  rw [relativeShift, relativeShift, h.exactStep z hz, depth_square, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1
  field_simp [hn]
  -- END PROOF

end LeanLibrary.InvariantScale
