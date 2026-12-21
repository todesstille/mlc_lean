module

public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Strict
public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Ray
public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Half
public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Branch
public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Limit
public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Position
public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Derivative
public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Uniqueness

public section
noncomputable section

namespace LeanLibrary.ZeroRayLanding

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
open LeanLibrary.RayQuadrant
open LeanLibrary.PeriodicLanding
open LeanLibrary.RayReturn

variable {g : ℂ → ℂ} {c : ℂ}

theorem zero_ray_fourth (hm : c ∈ mandelbrotSet) (hc : 0 < c.im) (h : ExternalSeries c g)
    (t : ℝ) (ht : 0 < t) : fourth (dynRay g 1 t) :=
  strict_ray (strict_signs h hc (series_signs hm hc h)) ht

theorem zero_preimage (hm : c ∈ mandelbrotSet) (hc : 0 < c.im) (h : ExternalSeries c g)
    {t : ℝ} (ht : 0 < t) :
    ∃! z : ℂ, 0 < z.re ∧ quadraticMap c z = dynRay g 1 t := by
  have hp := (zero_ray_fourth hm hc h _ (half_pos ht)).1
  exact ⟨_,⟨hp,half_step h ht⟩,fun _ hv => right_preimage_unique hv.1 hp hv.2 (half_step h ht)⟩

theorem zero_landing (hm : c ∈ mandelbrotSet) (hc : 0 < c.im) (h : ExteriorChart c g) :
    ∃ b : ℂ, Lands g 1 b ∧ quadraticMap c b = b ∧ b.im < 0 ∧
      1/2 < b.re ∧ 1 < ‖deriv (quadraticMap c) b‖ := by
  obtain ⟨b,_,hl,hf,_,_⟩ := periodic_landing h norm_one (p := 1) one_pos (by simp [squareIter])
  have he : quadraticMap c b = b := by simpa [IsPeriodicPt,IsFixedPt] using hf
  obtain ⟨hi,hr⟩ := lower_fixed hc (landing_lower hl (zero_ray_fourth hm hc h.toExternalSeries)) he
  exact ⟨b,hl,he,hi,hr,right_repelling c hr⟩

end LeanLibrary.ZeroRayLanding
