module

public import LeanLibrary.ComplexDynamics.CriticalVisits.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalReturnTests

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open LeanLibrary.FourRayReturn LeanLibrary.MovingReturnBoundary LeanLibrary.ReturnMembership
open LeanLibrary.SatelliteWakeMark LeanLibrary.LocalWake LeanLibrary.CriticalVisits
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.FiniteFrontierTests

def TestAt (a b : ℝ) (m j : ℕ) (c : ℂ) : Prop :=
  ∃ x y U, MarkedReturn c a b m x y U ∧ returnSample m j c ∈ closure U

def sampleRegion (a b : ℝ) (m j : ℕ) (r : ℂ) :=
  insert r {c ∈ mandelbrotSet ∩ openWake a b r | TestAt a b m j c}

end LeanLibrary.CriticalReturnTests
