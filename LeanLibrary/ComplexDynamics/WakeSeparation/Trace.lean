module

public import LeanLibrary.ComplexDynamics.WakeSeparation.Defs

public section

namespace LeanLibrary.WakeSeparation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding LeanLibrary.ClosedParameters
open LeanLibrary.TraceSeparator LeanLibrary.DynamicalRays LeanLibrary.WakeBoundary LeanLibrary.TwoWakeSides
open LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.LocalWake LeanLibrary.SatelliteWakeMark

theorem closed_trace_connected {u r : ℂ} (hu : ‖u‖ = 1) (hl : ParameterLands u r) :
    IsPreconnected (closedTrace u r) := by
  -- BEGIN PROOF
  have hp : IsPreconnected (parameterTrace u) :=
    isPreconnected_Ioi.image _ (parameter_ray_continuous hu)
  apply hp.subset_closure (fun _ hz => Set.mem_insert_of_mem _ hz)
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · exact trace_tip hl
  · exact subset_closure hz
  -- END PROOF

end LeanLibrary.WakeSeparation
