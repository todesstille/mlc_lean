module

public import LeanLibrary.ComplexDynamics.HighInjectivity.Defs

public section

namespace LeanLibrary.HighInjectivity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential

theorem pole_chart {c : ℂ} {g : ℂ → ℂ} (h : HighSeries c g) : smallChart g ∧ coversLarge g := by
  -- BEGIN PROOF
  have ha := h.analytic 0 (mem_ball_self zero_lt_one)
  obtain ⟨hi, hd⟩ := inverse_regular ha h.normalized
  exact ⟨chart_of_regular hi hd (reciprocal_external g),
    cover_by_inverse (reciprocal_external g) (large_inverse (inverse_image_nhds hi hd))⟩
  -- END PROOF

end LeanLibrary.HighInjectivity
