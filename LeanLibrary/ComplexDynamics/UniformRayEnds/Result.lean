module

public import LeanLibrary.ComplexDynamics.UniformRayEnds.Scale
public import LeanLibrary.ComplexDynamics.UniformRayEnds.Select
public import LeanLibrary.ComplexDynamics.UniformRayEnds.Stay
public import LeanLibrary.ComplexDynamics.UniformRayEnds.Sphere
public import LeanLibrary.ComplexDynamics.UniformRayEnds.Separation
public import LeanLibrary.ComplexDynamics.UniformRayEnds.Motion

public section
noncomputable section

namespace LeanLibrary.UniformRayEnds

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ExternalEscape

theorem repelling_end {n : ℕ} {c u x : ℂ} (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1)
    (hn : 0 < n) (he : squareIter n u = u) (hl : landsAt c u x)
    (hr : 1 < ‖deriv ((quadraticMap c)^[n]) x‖) : UniformEnd c u x := by
  intro ε hε
  obtain ⟨r,h0,h1,hb⟩ := persistent_barrier (periodic_end hc hu he hl) hr hε
  have hd := doubling_factor hn
  obtain ⟨s,hs,hi⟩ := persistent_start hc hu hl hd h0
  refine ⟨s,hs,?_⟩
  filter_upwards [self_mem_nhdsWithin,hi,
    (hb.filter_mono nhdsWithin_le_nhds : ∀ᶠ d in 𝓝[mandelbrotSet] c,
      barrier ((quadraticMap d)^[n]) x r)] with d hm ha h
  exact persistent_tail hm hu he hd h hs ha h1

theorem regular_barrier {n : ℕ} {c x y : ℂ} {ε : ℝ} (hf : (quadraticMap c)^[n] y = x)
    (hd : deriv ((quadraticMap c)^[n]) y ≠ 0) (he : 0 < ε) :
    ∃ r δ : ℝ, 0 < r ∧ r < ε ∧ 0 < δ ∧ ∀ᶠ d in 𝓝[mandelbrotSet] c,
      ∀ z ∈ sphere y r, δ < dist ((quadraticMap d)^[n] z) x := by
  obtain ⟨r,h0,h1,hs⟩ := regular_sphere hf hd he
  have hc : Continuous ((quadraticMap c)^[n]) :=
    continuous_iff_continuousAt.mpr fun z => (iterate_differentiable n c z).continuousAt
  obtain ⟨δ,hd',hw⟩ := sphere_distance (isCompact_sphere y r) hc hs
  exact ⟨r,δ,h0,h1,hd',sphere_motion hw⟩

end LeanLibrary.UniformRayEnds
