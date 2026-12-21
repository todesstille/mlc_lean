module

public import LeanLibrary.ComplexDynamics.ReturnLocus.Compact
public import LeanLibrary.ComplexDynamics.ReturnLocus.Orbit
public import LeanLibrary.ComplexDynamics.ReturnLocus.Restriction
public import LeanLibrary.ComplexDynamics.ReturnLocus.NoHit
public import LeanLibrary.ComplexDynamics.ReturnLocus.Core
public import LeanLibrary.ComplexDynamics.ReturnLocus.Same

public section
noncomputable section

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

variable {a b : ℝ} {m : ℕ} {r c x y : ℂ} {U : Set ℂ}

theorem connectivity_locus (h : WakeData a b m r) (hc : c ∈ openWake a b r)
    (k : MarkedReturn c a b m x y U) :
    c ∈ returnLocus a b m r ↔ IsConnected (trapped c (m+1) U) :=
  (orbit_test h hc k).trans (restriction_connected k).symm

theorem core_trapped (h : WakeData a b m r) (hc : c ∈ openWake a b r)
    (k : MarkedReturn c a b m x y U) (ht : c ∈ returnLocus a b m r)
    (hn : ¬ VisitsVertex c x) :
    cutCore mandelbrotSet c ⊆ connectedComponentIn (returnLocus a b m r) c :=
  same_return_component k.gap.landing.parameter
    (all_samples_core h hc k ((orbit_test h hc k).mp ht) (samples_miss hn m))

end LeanLibrary.ReturnLocus
