module

public import LeanLibrary.ComplexDynamics.RayAvoidance.Roof
public import LeanLibrary.ComplexDynamics.RayAvoidance.Energy
public import LeanLibrary.ComplexDynamics.RayAvoidance.Tip
public import LeanLibrary.ComplexDynamics.RayAvoidance.Arc
public import LeanLibrary.ComplexDynamics.RayAvoidance.Assemble

public section
noncomputable section

namespace LeanLibrary.RayAvoidance

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.RegularRayLift
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants

theorem ray_avoids {u c x : ℂ} (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1)
    (he : UniformEnd c u x) : Avoidance c u x := by
  intro K hk hn
  obtain ⟨B,hB⟩ := compact_roof hk
  obtain ⟨ε,hε,hi⟩ := end_clearance hk hn
  obtain ⟨s,hs,hh⟩ := he ε hε
  filter_upwards [self_mem_nhdsWithin,nearby_landing he hε,hh,
    arc_disjoint hc hu hk hn hs B] with d hd ha hb hm
  intro y hy
  exact ray_disjoint (hi (ha _ hy)) (fun _ ht ht' => hi (hb _ ht ht')) hm (hB _ hd)
    (fun _ ht => height_on_ray hd hu ht)

end LeanLibrary.RayAvoidance
