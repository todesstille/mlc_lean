module

public import LeanLibrary.ComplexDynamics.RationalLanding.Distinct
public import LeanLibrary.ComplexDynamics.RationalLanding.Finite
public import LeanLibrary.ComplexDynamics.RationalLanding.Subset
public import LeanLibrary.ComplexDynamics.RationalLanding.Pigeonhole
public import LeanLibrary.ComplexDynamics.RationalLanding.Integral
public import LeanLibrary.ComplexDynamics.RationalLanding.Denominator
public import LeanLibrary.ComplexDynamics.RationalLanding.Order
public import LeanLibrary.ComplexDynamics.RationalLanding.Uniqueness
public import LeanLibrary.ComplexDynamics.RationalLanding.Point

public section
noncomputable section

namespace LeanLibrary.RationalLanding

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

variable {g : ℂ → ℂ} {u c x : ℂ} {m n : ℕ}

theorem eventual_ray_lands (h : ExternalSeries c g) (hu : ‖u‖ = 1)
    (hm : m < n) (he : squareIter m u = squareIter n u) :
    ∃ x ∈ juliaBoundary c, Lands g u x ∧
      (quadraticMap c)^[m] x = (quadraticMap c)^[n] x := by
  have hf := endpoints_finite h hu he (finite_coincidence (distinct_iterates c hm))
  obtain ⟨hc,hb⟩ := ray_data h hu
  obtain ⟨w,hw,hl⟩ := finite_end_lands hc hf (isCompact_closedBall _ _) hb
  exact ⟨w,endpoint_boundary h hu hw,hl,endpoint_equation h hu he hw⟩

theorem finite_order_lands (h : ExternalSeries c g) (hu : ‖u‖ = 1)
    (ho : IsOfFinOrder u) : ∃! x, Lands g u x := by
  obtain ⟨m,n,hm,he⟩ := direction_repeats ho
  obtain ⟨w,_,hw,_⟩ := eventual_ray_lands h hu hm he
  exact ⟨w,hw,fun _ hy => landing_unique hy hw⟩

theorem rational_landing (h : ExternalSeries c g) (q : ℚ) :
    ∃! x, Lands g (direction (q : ℝ)) x :=
  finite_order_lands h (direction_norm _)
    (rational_order q (rational_multiple q) (direction_integer q.num))

theorem quadratic_rational_landing (hc : c ∈ mandelbrotSet) :
    ∃ g, ExteriorChart c g ∧ ∀ q : ℚ, ∃! x, Lands g (direction (q : ℝ)) x := by
  obtain ⟨G,hG⟩ := exterior_chart hc
  exact ⟨G,hG,rational_landing hG.toExternalSeries⟩

end LeanLibrary.RationalLanding
