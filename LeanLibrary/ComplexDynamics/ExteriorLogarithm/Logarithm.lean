module

public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Defs

public section

namespace LeanLibrary.ExteriorLogarithm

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

theorem log_numerator {g : ℂ → ℂ} {x : ℂ} (hc : ContinuousOn (numerator g x) unitBall)
    (hn : 0 ∉ numerator g x '' unitBall)
    (he : ∀ z ∈ puncturedBall, numerator g x z = (externalPoint g z - x)*z) :
    ∃ B, diskLog g x B := by
  -- BEGIN PROOF
  obtain ⟨B, hb, hB⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp disk_simply_connected isOpen_ball hc hn
  exact ⟨B, hb, fun z hz ↦ (hB hz.1).trans (he z hz)⟩
  -- END PROOF

end LeanLibrary.ExteriorLogarithm
