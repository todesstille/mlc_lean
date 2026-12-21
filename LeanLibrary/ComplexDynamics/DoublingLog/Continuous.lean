module

public import LeanLibrary.ComplexDynamics.DoublingLog.Defs

public section

namespace LeanLibrary.DoublingLog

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

theorem defect_continuous {T : ℝ} {L : ℂ → ℂ} (hl : ContinuousOn L (collar T)) :
    ContinuousOn (defect L) (collar (T/2)) := by
  -- BEGIN PROOF
  have hs : MapsTo (fun z : ℂ => z^2) (collar (T/2)) (collar T) :=
    fun z hz => (square_collar hz (depth_square z)).2
  have hi : collar (T/2) ⊆ collar T := fun z hz => (square_collar hz (depth_square z)).1
  exact (hl.comp (continuous_id.pow 2).continuousOn hs).sub (continuousOn_const.mul (hl.mono hi))
  -- END PROOF

end LeanLibrary.DoublingLog
