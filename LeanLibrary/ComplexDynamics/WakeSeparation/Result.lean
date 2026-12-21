module

public import LeanLibrary.ComplexDynamics.WakeSeparation.Trace
public import LeanLibrary.ComplexDynamics.WakeSeparation.Different
public import LeanLibrary.ComplexDynamics.WakeSeparation.Both
public import LeanLibrary.ComplexDynamics.WakeSeparation.Sides
public import LeanLibrary.ComplexDynamics.WakeSeparation.Contact
public import LeanLibrary.ComplexDynamics.WakeSeparation.Complement

public section
noncomputable section

namespace LeanLibrary.WakeSeparation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding LeanLibrary.ClosedParameters
open LeanLibrary.TraceSeparator LeanLibrary.DynamicalRays LeanLibrary.WakeBoundary LeanLibrary.TwoWakeSides
open LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.LocalWake LeanLibrary.SatelliteWakeMark

variable {a b d e : ℝ} {m n : ℕ} {r s : ℂ}

theorem wake_wall (h : WakeData a b m r) :
    IsPreconnected (frontier (openWake a b r)) ∧ r ∈ frontier (openWake a b r) := by
  rw [boundary_agreement h]
  exact common_tip_connected (closed_trace_connected (direction_norm _) h.left)
    (closed_trace_connected (direction_norm _) h.right)

theorem disjoint_walls (h : WakeData a b m r) (k : WakeData d e n s) (hne : r ≠ s) :
    Disjoint (frontier (openWake a b r)) (frontier (openWake d e s)) := by
  rw [boundary_agreement h,boundary_agreement k]
  unfold wakeBoundary
  have ha := direction_norm a
  have hb := direction_norm b
  have hd := direction_norm d
  have he := direction_norm e
  rw [Set.disjoint_union_left,Set.disjoint_union_right,Set.disjoint_union_right]
  exact ⟨⟨trace_separation ha hd h.left k.left hne,trace_separation ha he h.left k.right hne⟩,
    trace_separation hb hd h.right k.left hne,trace_separation hb he h.right k.right hne⟩

theorem wake_complement_connected (h : WakeData a b m r) :
    IsPreconnected (openWake a b r)ᶜ := by
  obtain ⟨he,ho,hv,hu⟩ := outside_formula h
  have hf := (wake_wall h).1
  rw [boundary_agreement h] at hf
  rw [he]
  exact outside_connected hf isPreconnected_connectedComponentIn
    (touches_wall (wake_open h) ho hu hv he)

end LeanLibrary.WakeSeparation
