module

public import LeanLibrary.ComplexDynamics.CompactRayArc.Trace
public import LeanLibrary.ComplexDynamics.CompactRayArc.Closed
public import LeanLibrary.ComplexDynamics.CompactRayArc.Characterize
public import LeanLibrary.ComplexDynamics.CompactRayArc.Neighborhood
public import LeanLibrary.ComplexDynamics.CompactRayArc.Distance
public import LeanLibrary.ComplexDynamics.CompactRayArc.Outside
public import LeanLibrary.ComplexDynamics.CompactRayArc.Cusp
public import LeanLibrary.ComplexDynamics.CompactRayArc.Mandelbrot

public section
noncomputable section

namespace LeanLibrary.CompactRayArc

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

variable {u c x : ℂ} {S : Set ℝ} {V : Set ℂ}

theorem arc_stability (hu : ‖u‖ = 1) (hc : c ∈ mandelbrotSet)
    (hs : IsCompact S) (hp : S ⊆ Ioi 0) (ho : IsOpen V)
    (ha : ∀ t ∈ S, dynRay (seriesAt c) u t ∈ V) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, ∀ t ∈ S, dynRay (seriesAt d) u t ∈ V := by
  have hb := bad_closed (trace_compact hu hs hp) ho
  have he := good_near hb ((good_iff hc).mpr ha)
  exact he.mono (fun _ hw => (good_iff hw.1).mp hw.2)

theorem uniform_separation (hu : ‖u‖ = 1) (hc : c ∈ mandelbrotSet)
    (hx : x ∈ filled c) (hs : IsCompact S) (hp : S ⊆ Ioi 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d in 𝓝[mandelbrotSet] c,
      ∀ t ∈ S, r < dist (dynRay (seriesAt d) u t) x := by
  obtain ⟨r,hr,he⟩ := arc_separation hu hc hx hs hp
  exact ⟨r,hr,arc_stability hu hc hs hp (distance_open x r) he⟩

theorem initial_zero_arc {a b : ℝ} (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d in 𝓝[mandelbrotSet] (1/4 : ℂ),
      ∀ t ∈ Icc a b, r < dist (dynRay (seriesAt d) 1 t) (1/2) :=
  uniform_separation norm_one cusp_in_mandelbrot cusp_in_filled isCompact_Icc
    (fun _ ht => ha.trans_le ht.1)

end LeanLibrary.CompactRayArc
