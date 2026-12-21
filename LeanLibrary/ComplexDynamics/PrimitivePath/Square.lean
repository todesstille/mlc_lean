module

public import LeanLibrary.ComplexDynamics.PrimitivePath.Defs

public section

namespace LeanLibrary.PrimitivePath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch

theorem mirror_parameter {g k j : ℂ → ℂ} (hg : ∀ᶠ z in 𝓝 (1:ℂ), g z = k z ^ 2)
    (hm : Tendsto (mirror k j) (𝓝 0) (𝓝 1))
    (he : ∀ᶠ t in 𝓝 (0:ℂ), k (mirror k j t) = -k (radiusPath 1 t)) :
    ∀ᶠ t in 𝓝 (0:ℂ), g (mirror k j t) = g (radiusPath 1 t) := by
  -- BEGIN PROOF
  have hc : ContinuousAt (radiusPath 1) (0 : ℂ) := by
    unfold radiusPath
    fun_prop
  have hr : Tendsto (radiusPath 1) (𝓝 0) (𝓝 1) := by
    simpa [radiusPath] using hc.tendsto
  filter_upwards [hm.eventually hg, hr.eventually hg, he] with t h₁ h₂ h₃
  rw [h₁, h₂, h₃, neg_sq]
  -- END PROOF

end LeanLibrary.PrimitivePath
