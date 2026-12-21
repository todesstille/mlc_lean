module

public import LeanLibrary.ComplexDynamics.ExternalUniformization.Coincidence
public import LeanLibrary.ComplexDynamics.ExternalUniformization.Step
public import LeanLibrary.ComplexDynamics.ExternalUniformization.Injective
public import LeanLibrary.ComplexDynamics.ExternalUniformization.Root
public import LeanLibrary.ComplexDynamics.ExternalUniformization.Negative
public import LeanLibrary.ComplexDynamics.ExternalUniformization.Preimage
public import LeanLibrary.ComplexDynamics.ExternalUniformization.Late
public import LeanLibrary.ComplexDynamics.ExternalUniformization.Surjective

public section
noncomputable section

namespace LeanLibrary.ExternalUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape

variable {g : ℂ → ℂ} {c : ℂ}

theorem external_injective (hc : c ∈ mandelbrotSet) (h : ExternalSeries c g) :
    InjOn (externalPoint g) puncturedBall := by
  intro z hz w hw he
  obtain ⟨n,hn⟩ := equal_powers h hz hw he
  exact descend_equal h hz hw he (fun _ hu _ hv => pull_equal hc h hu hv) hn

theorem external_preimage (h : ExternalSeries c g) (w : ℂ)
    (hw : quadraticMap c w ∈ externalPoint g '' puncturedBall) :
    w ∈ externalPoint g '' puncturedBall := by
  obtain ⟨u,hu,he⟩ := hw
  obtain ⟨z,hz,rfl⟩ := disk_has_root hu
  exact preimage_step h hz (negative_domain hz) he

theorem external_surjective (h : ExternalSeries c g) :
    SurjOn (externalPoint g) puncturedBall (outside c) := by
  intro w hw
  obtain ⟨n,hn⟩ := eventual_preimage h hw
  exact descend_preimage (external_preimage h) hn

theorem exterior_chart (hc : c ∈ mandelbrotSet) : ∃ g, ExteriorChart c g := by
  obtain ⟨g,hg⟩ := external_series hc
  exact ⟨g,hg,external_maps hg,external_injective hc hg,external_surjective hg⟩

end LeanLibrary.ExternalUniformization
