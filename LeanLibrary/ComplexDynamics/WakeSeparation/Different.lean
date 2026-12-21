module

public import LeanLibrary.ComplexDynamics.WakeSeparation.Defs

public section

namespace LeanLibrary.WakeSeparation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding LeanLibrary.ClosedParameters
open LeanLibrary.TraceSeparator LeanLibrary.DynamicalRays LeanLibrary.WakeBoundary LeanLibrary.TwoWakeSides
open LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.LocalWake LeanLibrary.SatelliteWakeMark

theorem trace_separation {u v r s : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr : ParameterLands u r)
    (hs : ParameterLands v s) (h : r ≠ s) : Disjoint (closedTrace u r) (closedTrace v s) := by
  -- BEGIN PROOF
  refine closed_traces_disjoint hu hv ?_ hr hs h
  intro he
  subst v
  exact h (parameter_landing_unique hr hs)
  -- END PROOF

end LeanLibrary.WakeSeparation
