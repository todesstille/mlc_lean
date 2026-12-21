module

public import LeanLibrary.ComplexDynamics.ExternalUniformization.Defs

public section

namespace LeanLibrary.ExternalUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape

theorem eventual_preimage {c w : ℂ} {g : ℂ → ℂ} (h : ExternalSeries c g)
    (hw : w ∈ outside c) :
    ∃ n : ℕ, (quadraticMap c)^[n] w ∈ externalPoint g '' puncturedBall := by
  -- BEGIN PROOF
  have hcover : ∀ᶠ R : ℝ in atTop,
      ∀ v : ℂ, R < ‖v‖ → v ∈ externalPoint g '' puncturedBall := (chart_at_infinity h).2.1
  obtain ⟨R, hR⟩ := hcover.exists
  obtain ⟨n, hn⟩ := ((outside_criterion.mp hw).eventually (eventually_gt_atTop R)).exists
  exact ⟨n, hR _ hn⟩
  -- END PROOF

end LeanLibrary.ExternalUniformization
