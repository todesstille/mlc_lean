module

public import LeanLibrary.ComplexDynamics.SeparatedLanding.Threshold
public import LeanLibrary.ComplexDynamics.SeparatedLanding.Enter
public import LeanLibrary.ComplexDynamics.SeparatedLanding.Ratio
public import LeanLibrary.ComplexDynamics.SeparatedLanding.Narrow
public import LeanLibrary.ComplexDynamics.SeparatedLanding.Weaken
public import LeanLibrary.ComplexDynamics.SeparatedLanding.Cauchy
public import LeanLibrary.ComplexDynamics.SeparatedLanding.Choose
public import LeanLibrary.ComplexDynamics.SeparatedLanding.Approximate

public section
noncomputable section

namespace LeanLibrary.SeparatedLanding

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar
open LeanLibrary.UniformRayBand
open LeanLibrary.RayTailContraction
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ClosedRay
open LeanLibrary.ExternalEscape

variable {g : ℂ → ℂ} {c : ℂ}

theorem separated_tails (h : ExternalSeries c g) (hs : postSeparated c) : uniformTails g := by
  obtain ⟨n,hn,U,ho,hi,ρ,hr,he⟩ := secant_expansion hs
  have hd : 1 < (2:ℝ)^n := one_lt_pow₀ (by norm_num) hn.ne'
  intro ε hε
  let δ := min ε (ρ/2)
  have hδ : 0 < δ := lt_min hε (by positivity)
  obtain ⟨T,ht,hb⟩ := band_threshold (uniform_band h ho hi (half_pos hδ) (2^n))
  refine ⟨T,ht,tail_mono (δ := δ) ?_ (min_le_left _ _)⟩
  apply contract_tail (f := (quadraticMap c)^[n]) (V := squareIter n) (D := 2^n)
  refine ⟨hd,hδ,fun _ hu _ hw => ray_iterate h hu hw n,
    fun _ hu => power_direction_norm hu n,?_,?_⟩
  · intro u hu t ht' hT
    exact narrow_expansion (he _ (near_boundary hd (hb t ht' hT) hu)) (min_le_right _ _)
  · intro u hu t s ht' hts hT hv
    exact band_ratio ht' hts hv (hb t ht' (hts.trans_lt hT)) hu

theorem separated_landing (h : ExteriorChart c g) (hs : postSeparated c) {u : ℂ} (hu : ‖u‖ = 1) :
    RayEnd c g u (traceRay g u) :=
  ⟨h,hu,trace_lands (ray_cauchy (separated_tails h.toExternalSeries hs) hu)⟩

end LeanLibrary.SeparatedLanding
