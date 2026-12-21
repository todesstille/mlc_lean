module

public import LeanLibrary.ComplexDynamics.ParameterContinuity.Defs

public section

namespace LeanLibrary.ParameterContinuity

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
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability
open LeanLibrary.CriticalCoordinate

theorem seq_continuous {f : ℂ → ℂ} {c : ℂ}
    (h : ∀ b : ℕ → ℂ, Tendsto b atTop (𝓝 c) → Tendsto (f ∘ b) atTop (𝓝 (f c))) :
    ContinuousAt f c := by
  -- BEGIN PROOF
  exact tendsto_iff_seq_tendsto.mpr h
  -- END PROOF

end LeanLibrary.ParameterContinuity
