module

public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Defs

public section

namespace LeanLibrary.ExteriorLogarithm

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

theorem numerator_continuous {c : ℂ} {g : ℂ → ℂ} (h : ExternalSeries c g) (x : ℂ) :
    ContinuousOn (numerator g x) unitBall := by
  -- BEGIN PROOF
  exact h.analytic.continuousOn.sub (continuousOn_const.mul continuousOn_id)
  -- END PROOF

end LeanLibrary.ExteriorLogarithm
