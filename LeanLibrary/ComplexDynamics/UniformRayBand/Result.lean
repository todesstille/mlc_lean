module

public import LeanLibrary.ComplexDynamics.UniformRayBand.Approaching
public import LeanLibrary.ComplexDynamics.UniformRayBand.BoundedShift
public import LeanLibrary.ComplexDynamics.UniformRayBand.AtCenter
public import LeanLibrary.ComplexDynamics.UniformRayBand.Coincidence
public import LeanLibrary.ComplexDynamics.UniformRayBand.RayRescale
public import LeanLibrary.ComplexDynamics.UniformRayBand.BandFailure

public section
noncomputable section

namespace LeanLibrary.UniformRayBand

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

variable {g : ℂ → ℂ} {c : ℂ} {U : Set ℂ} {ε : ℝ} {a b : ℕ → ℂ}

theorem some_close (h : ExternalSeries c g) (ho : IsOpen U) (hi : juliaBoundary c ⊆ U)
    (he : 0 < ε) (ha : Approach a) (hb : containedShifts b) :
    ∃ n, externalPoint g (a n) ∈ U ∧ dist (externalPoint g (a n)) (rescale g (a n) (b n)) < ε := by
  obtain ⟨w,hw,s,hs,hl⟩ := shift_subsequence hb
  have ha' := approach_subseq ha hs
  obtain ⟨r,f,hf⟩ := cluster_exists h ha' right_properties.1
  have hx := hi (cluster_range h ha' hf right_properties.2.2)
  obtain ⟨i,hu,hd⟩ := cluster_close ho hx he (cluster_center hf)
    (moving_cluster_limit h ha' hf hw (b := b ∘ s) hl)
  exact ⟨s (r i),hu,hd⟩

theorem uniform_band (h : ExternalSeries c g) (ho : IsOpen U) (hi : juliaBoundary c ⊆ U)
    (he : 0 < ε) (D : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), goodBand g U D ε t := by
  by_contra hn
  obtain ⟨t,u,v,ht,hl,hu,hv,hbad⟩ := band_failure hn
  obtain ⟨i,ha,hb⟩ := some_close h ho hi he (radii_approach hu ht hl) (band_shifts hv)
  apply hbad i
  exact ⟨ha,by rw [ray_rescale g (hu i) (ht i)] at hb; exact hb⟩

end LeanLibrary.UniformRayBand
