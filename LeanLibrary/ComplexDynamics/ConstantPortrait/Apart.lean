module

public import LeanLibrary.ComplexDynamics.ConstantPortrait.Defs

public section

namespace LeanLibrary.ConstantPortrait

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
open LeanLibrary.RayPersistence
open LeanLibrary.AnalyticLanding
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions

theorem apart_near {p : ℕ} {c u v : ℂ} (hc : c ∈ rayRegular p) (hp : 0 < p)
    (hu : periodicDirection p u) (hv : periodicDirection p v) (h : ¬ together c u v) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, ¬ together d u v := by
  -- BEGIN PROOF
  obtain ⟨x, hx, _⟩ := end_exists hc.1 hp hu
  obtain ⟨y, hy, _⟩ := end_exists hc.1 hp hv
  have hxy : x ≠ y := by
    intro he
    exact h ⟨x, hx, he.symm ▸ hy⟩
  have hε : 0 < dist x y / 3 := div_pos (dist_pos.mpr hxy) (by norm_num)
  have hu' := stable_landing hc.1 hu.1 hp hu.2 hx (regular_repelling hc hp hu hx) hε
  have hv' := stable_landing hc.1 hv.1 hp hv.2 hy (regular_repelling hc hp hv hy) hε
  filter_upwards [hu', hv'] with d hd₁ hd₂
  rintro ⟨z, hz₁, hz₂⟩
  have h₁ := mem_ball.mp (hd₁ z hz₁)
  have h₂ := mem_ball.mp (hd₂ z hz₂)
  rw [dist_comm z x] at h₁
  linarith [dist_triangle x z y, dist_pos.mpr hxy]
  -- END PROOF

end LeanLibrary.ConstantPortrait
