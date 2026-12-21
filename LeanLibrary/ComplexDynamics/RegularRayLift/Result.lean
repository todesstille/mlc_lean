module

public import LeanLibrary.ComplexDynamics.RegularRayLift.Time
public import LeanLibrary.ComplexDynamics.RegularRayLift.Lift
public import LeanLibrary.ComplexDynamics.RegularRayLift.Prevent
public import LeanLibrary.ComplexDynamics.RegularRayLift.Ray
public import LeanLibrary.ComplexDynamics.RegularRayLift.Limit

public section
noncomputable section

namespace LeanLibrary.RegularRayLift

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalEscape

theorem pullback_uniform {n : ℕ} {c x y u : ℂ} (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1)
    (hl : landsAt c u y) (hf : (quadraticMap c)^[n] y = x)
    (hd : deriv ((quadraticMap c)^[n]) y ≠ 0) (he : UniformEnd c (squareIter n u) x) :
    UniformEnd c u y := by
  intro ε hε
  obtain ⟨r,δ,h0,h1,hδ,hs⟩ := regular_barrier hf hd hε
  obtain ⟨s,hp,hi⟩ := he δ hδ
  obtain ⟨b,hb,ht,hb'⟩ := regular_time (n := n) hc hu hl hp h0
  refine ⟨b,hb,?_⟩
  filter_upwards [self_mem_nhdsWithin,hs,hi,hb'] with d hm ha h hd'
  have hw := stay_on_sheet (lift_continuous hm hu) hd' ha (image_small hm hu ht h)
  exact fun t hp' ht' => ball_subset_ball h1.le (hw t hp' ht')

end LeanLibrary.RegularRayLift
