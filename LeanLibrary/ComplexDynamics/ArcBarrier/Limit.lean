module

public import LeanLibrary.ComplexDynamics.ArcBarrier.Defs

public section

namespace LeanLibrary.ArcBarrier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet
open LeanLibrary.UniformPetalDrift
open LeanLibrary.DriftBarrier
open LeanLibrary.PetalBarrier
open LeanLibrary.MovingBarrier
open LeanLibrary.RayBarrier

theorem score_limit {H : ℂ → ℝ} {γ : ℝ → ℂ} {s : ℝ} {a : ℂ} (hh : Continuous H)
    (hs : 0 < s) (hp : ∀ t : ℝ, 0 < t → t ≤ s → 0 < H (γ t))
    (hl : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 a)) : 0 ≤ H a := by
  -- BEGIN PROOF
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hu : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Iio s :=
    nhdsWithin_le_nhds (Iio_mem_nhds hs)
  apply ge_of_tendsto (hh.continuousAt.tendsto.comp hl)
  filter_upwards [ht, hu] with t ht hu
  exact (hp t ht (le_of_lt hu)).le
  -- END PROOF

end LeanLibrary.ArcBarrier
