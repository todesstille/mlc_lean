module

public import LeanLibrary.ComplexDynamics.BasinApproximants.Defs

public section

namespace LeanLibrary.BasinApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk

theorem critical_missed {c z : ℂ} {F : ℂ → ℂ} (h : HighApprox c F) (hz : z ∈ puncturedBall) :
    highPoint c F (radiusStep c z) ≠ c := by
  -- BEGIN PROOF
  have hn : z ≠ 0 := Set.mem_singleton_iff.not.mp hz.2
  have hh := h.height _ (scaled_punctured c hz)
  rw [height_double hn (step_norm c z)] at hh
  have hs := target_strict c hz
  have hc : potential c c = 2 * potential c 0 := (critical_height c).1
  intro he
  rw [he, hc] at hh
  linarith
  -- END PROOF

end LeanLibrary.BasinApproximants
