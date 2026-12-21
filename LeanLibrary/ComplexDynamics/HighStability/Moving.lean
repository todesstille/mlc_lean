module

public import LeanLibrary.ComplexDynamics.HighStability.Defs

public section

namespace LeanLibrary.HighStability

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

theorem moving_step {b : ℕ → ℂ} {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {g : ℂ → ℂ} {c z : ℂ}
    (hl : SeriesLimit F s g) (hz : z ∈ unitBall)
    (ht : Tendsto (fun n => radiusStep (b n) z) atTop (𝓝 (radiusStep c z))) :
    Tendsto (fun n => F (s n) (radiusStep (b (s n)) z)) atTop (𝓝 (g (radiusStep c z))) := by
  -- BEGIN PROOF
  exact family_moving (a := fun n => radiusStep (b n) z) hl ht (scaled_disk c hz)
  -- END PROOF

end LeanLibrary.HighStability
