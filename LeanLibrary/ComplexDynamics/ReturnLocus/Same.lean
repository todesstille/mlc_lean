module

public import LeanLibrary.ComplexDynamics.ReturnLocus.Defs

public section

namespace LeanLibrary.ReturnLocus

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open LeanLibrary.FourRayReturn LeanLibrary.MovingReturnBoundary LeanLibrary.ReturnMembership
open LeanLibrary.SatelliteWakeMark LeanLibrary.LocalWake LeanLibrary.CriticalVisits
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.FiniteFrontierTests
open LeanLibrary.CriticalReturnTests
open LeanLibrary.CompactSides LeanLibrary.FiniteSeparation LeanLibrary.FiniteCutCore
open LeanLibrary.ParameterRays LeanLibrary.ClosedParameters LeanLibrary.DynamicalRays
open LeanLibrary.FiniteReturnFrontier
open LeanLibrary.ClosedReturnMap LeanLibrary.TrappedReturn LeanLibrary.ReturnConnectivity LeanLibrary.ReturnMembership
open LeanLibrary.MandelbrotConnected

theorem same_return_component {a b : ℝ} {m : ℕ} {r c : ℂ}
    (hm : c ∈ mandelbrotSet) (hi : cutCore mandelbrotSet c ⊆ returnLocus a b m r) :
    cutCore mandelbrotSet c ⊆ connectedComponentIn (returnLocus a b m r) c := by
  -- BEGIN PROOF
  exact core_in_component isCompact_mandelbrotSet mandelbrot_connected.isPreconnected hm hi
  -- END PROOF

end LeanLibrary.ReturnLocus
