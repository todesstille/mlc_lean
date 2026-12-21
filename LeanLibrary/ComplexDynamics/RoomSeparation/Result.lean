module

public import LeanLibrary.ComplexDynamics.RoomSeparation.Regular
public import LeanLibrary.ComplexDynamics.RoomSeparation.Pair
public import LeanLibrary.ComplexDynamics.RoomSeparation.Imaginary
public import LeanLibrary.ComplexDynamics.RoomSeparation.Sides
public import LeanLibrary.ComplexDynamics.RoomSeparation.Stay
public import LeanLibrary.ComplexDynamics.RoomSeparation.Reverse

public section
noncomputable section

namespace LeanLibrary.RoomSeparation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion

variable {g : ℂ → ℂ} {c x u v a b : ℂ} {U : Set ℂ}

theorem cut_width (h : Cut c g x u v) : ∃ d, angularWidth u v d := by
  obtain ⟨s,t,_,_,hd⟩ := oriented_width h.pair.left.unit h.pair.right.unit h.distinct
    (lift_unit h.pair.left.unit)
  exact ⟨_,hd⟩

theorem gate_exists (h : RayModel c g) (hr : Room c U)
    (hb : b ∈ filled c) (hn : b ∉ closure U) : ∃ x, Gate c g U b x := by
  obtain ⟨a,ha⟩ := hr.connected.nonempty
  have hf := hr.inside ha
  obtain ⟨s,hs,t,_,he,hd⟩ := distinct_logs h.trace h.tails hr.opened hr.bounded hr.boundary ha hn hf hb
  let x := traceRay g s
  have hx : x ∈ frontier U := hs
  have hx' : x ∉ U := by rw [hr.opened.frontier_eq] at hx; exact hx.2
  have ha' : x ≠ a := fun e => hx' (e.symm ▸ ha)
  have hb' : x ≠ b := fun e => hn (e ▸ frontier_subset_closure hx)
  have hp := cut_of_angles h.trace h.parameter he (regular_boundary h (hr.boundary hx)) hd
  obtain ⟨d,hwidth⟩ := cut_width hp
  have hk := log_detects_turn h.trace hf hb he ha' hb' hd
  refine ⟨x,hx,?_⟩
  rcases turn_sides hp hwidth (filled_off_pair hp.pair.left hp.pair.right hf ha'.symm)
      (filled_off_pair hp.pair.left hp.pair.right hb hb'.symm) hk with h1 | h2
  · exact ⟨_,_,hp,stay_in_side (cut_reverse hp) (width_reverse hwidth)
      hr.connected.isPreconnected hr.inside hx' ha h1.1,h1.2⟩
  · exact ⟨_,_,cut_reverse hp,stay_in_side hp hwidth
      hr.connected.isPreconnected hr.inside hx' ha h2.1,h2.2⟩

end LeanLibrary.RoomSeparation
