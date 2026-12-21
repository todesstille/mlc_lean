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

theorem shift_continuous {T : ℝ} {L j : ℂ → ℂ} (h : Doubling T j L) :
    ContinuousOn (relativeShift L) (collar T) := by
  -- BEGIN PROOF
  have hd : ContinuousOn (fun z => (depth z : ℂ)) (collar T) :=
    Complex.continuous_ofReal.comp_continuousOn (depth_continuous.mono (fun _ hz => hz.1))
  have hn (z : ℂ) (hz : z ∈ collar T) : (depth z : ℂ) ≠ 0 := by
    exact_mod_cast (depth_pos hz.1).ne'
  exact continuousOn_const.sub (h.continuous.div hd hn)
  -- END PROOF

end LeanLibrary.InvariantScale
