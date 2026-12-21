module

public import LeanLibrary.ComplexDynamics.RayPersistence.Start
public import LeanLibrary.ComplexDynamics.RayPersistence.Stable
public import LeanLibrary.ComplexDynamics.RayPersistence.Dynamics
public import LeanLibrary.ComplexDynamics.RayPersistence.Lands
public import LeanLibrary.ComplexDynamics.RayPersistence.Return
public import LeanLibrary.ComplexDynamics.RayPersistence.Control

public section
noncomputable section

namespace LeanLibrary.RayPersistence

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn

variable {c u x : ℂ} {p : ℕ} {ε : ℝ}

theorem stable_landing (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1)
    (hp : 0 < p) (he : squareIter p u = u) (hl : landsAt c u x)
    (hr : 1 < ‖deriv ((quadraticMap c)^[p]) x‖) (hε : 0 < ε) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, ∀ y, landsAt d u y → y ∈ ball x ε := by
  have hf := periodic_end hc hu he hl
  obtain ⟨r,h0,h1,hb⟩ := persistent_barrier hf hr hε
  have hd : 1 < (2 : ℝ)^p := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (dyadic_scale hp)
  obtain ⟨s,hs,hi⟩ := start_arc hd h0 hl
  filter_upwards [self_mem_nhdsWithin, (hb.filter_mono nhdsWithin_le_nhds : ∀ᶠ d in 𝓝[mandelbrotSet] c, barrier ((quadraticMap d)^[p]) x r),
    stable_arc hc hu hs hi] with d hm hbr har
  intro y hy
  obtain ⟨ha,hj⟩ := periodic_arc hm hu he
  exact arc_endpoint_control ha hbr hj hd hs har hy h1

end LeanLibrary.RayPersistence
