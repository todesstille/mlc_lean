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

theorem shift_right {T : ℝ} {L j : ℂ → ℂ} (hj : CollarMap T j) (h : Doubling T j L) :
    MapsTo (relativeShift L) (collar T) rightPlane := by
  -- BEGIN PROOF
  intro z hz
  have hp := depth_pos hz.1
  have hjz := depth_pos (hj.maps hz)
  rw [depth_ratio h hz] at hjz
  change 0 < (1 - L z / (depth z : ℂ)).re
  rw [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re, sub_pos]
  exact (div_lt_iff₀ hp).mpr (by linarith)
  -- END PROOF

end LeanLibrary.InvariantScale
