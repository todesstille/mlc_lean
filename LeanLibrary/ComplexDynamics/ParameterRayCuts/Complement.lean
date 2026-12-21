module

public import LeanLibrary.ComplexDynamics.ParameterRayCuts.Defs

public section

namespace LeanLibrary.ParameterRayCuts

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.CompactSides LeanLibrary.FiniteSeparation LeanLibrary.FiniteCutCore LeanLibrary.FiniteFrontierTests
open LeanLibrary.ClosedParameters LeanLibrary.ParameterRays LeanLibrary.MandelbrotConnected

theorem away_from_trace {u x r : ℂ} (hu : ‖u‖ = 1) (hx : x ∈ mandelbrotSet) (hn : x ≠ r) :
    x ∉ closedTrace u r := by
  -- BEGIN PROOF
  rintro (he | htrace)
  · exact hn he
  · exact (trace_escapes hu htrace) hx
  -- END PROOF

end LeanLibrary.ParameterRayCuts
