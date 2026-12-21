module

public import LeanLibrary.ComplexDynamics.NestedWakes.Enter
public import LeanLibrary.ComplexDynamics.NestedWakes.Avoid
public import LeanLibrary.ComplexDynamics.NestedWakes.Nest
public import LeanLibrary.ComplexDynamics.NestedWakes.Outside
public import LeanLibrary.ComplexDynamics.NestedWakes.Apart

public section
noncomputable section

namespace LeanLibrary.NestedWakes

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding LeanLibrary.ClosedParameters
open LeanLibrary.TraceSeparator LeanLibrary.DynamicalRays LeanLibrary.WakeBoundary LeanLibrary.TwoWakeSides
open LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.LocalWake LeanLibrary.SatelliteWakeMark
open LeanLibrary.WakeSeparation

variable {a b d e : ℝ} {m n : ℕ} {r s : ℂ}

theorem wake_nesting (h : WakeData a b m r) (k : WakeData d e n s)
    (hs : s ∈ openWake a b r) : closure (openWake d e s) ⊆ openWake a b r := by
  have hn : r ≠ s := fun he => root_not_open h (he.symm ▸ hs)
  have hi := side_enters (wake_wall k).1 (wake_open h) (disjoint_walls k h hn.symm)
    ⟨s,(wake_wall k).2,hs⟩
  exact inclusion_from_wall (wake_complement_connected h) (wake_open k)
    (zero_exterior h) (zero_exterior k) hi
    (fun _ hp hd hz ht => side_avoids hp (wake_open k) hd hz ht)

theorem closed_wake_nesting (h : WakeData a b m r) (k : WakeData d e n s)
    (hs : s ∈ openWake a b r) : closedWake d e s ⊆ mandelbrotSet ∩ openWake a b r :=
  fun _ hz => ⟨hz.1,wake_nesting h k hs hz.2⟩

theorem wakes_separate (h : WakeData a b m r) (k : WakeData d e n s) (hn : r ≠ s)
    (hs : s ∉ openWake a b r) (hr : r ∉ openWake d e s) :
    Disjoint (closure (openWake a b r)) (closure (openWake d e s)) := by
  have ha := side_avoids (wake_wall h).1 (wake_open k) (disjoint_walls h k hn) (wake_wall h).2 hr
  have hb := side_avoids (wake_wall k).1 (wake_open h) (disjoint_walls k h hn.symm) (wake_wall k).2 hs
  exact closures_apart isPreconnected_connectedComponentIn (wake_open k) (wake_wall h).2 ha hb
    (fun _ hx hp hd ht => side_avoids hp (wake_open k) hd hx ht)

end LeanLibrary.NestedWakes
