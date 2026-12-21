module

public import LeanLibrary.ComplexDynamics.CriticalProduct.Defs

public section

namespace LeanLibrary.CriticalProduct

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
open LeanLibrary.ParameterContinuity

theorem coord_decay {c : ℂ} {r : ℝ} (hl : Tendsto (fun n : ℕ => r^((2:ℕ)^n)) atTop (𝓝 0))
    (hf : Tendsto Prod.fst (around c) atTop)
    (he : ∀ᶠ p in around c, ‖iterCoord p.1 p.2‖ ≤ r^((2:ℕ)^p.1)) :
    Tendsto (fun p : ℕ × ℂ => iterCoord p.1 p.2) (around c) (𝓝 0) := by
  -- BEGIN PROOF
  have ht : Tendsto (fun p : ℕ × ℂ => r ^ ((2 : ℕ) ^ p.1)) (around c) (𝓝 0) :=
    hl.comp hf
  exact squeeze_zero_norm' he ht
  -- END PROOF

end LeanLibrary.CriticalProduct
