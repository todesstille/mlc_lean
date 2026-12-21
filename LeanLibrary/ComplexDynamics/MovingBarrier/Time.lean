module

public import LeanLibrary.ComplexDynamics.MovingBarrier.Defs

public section

namespace LeanLibrary.MovingBarrier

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

theorem time_window (q : ℕ) {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t ∧ t < r ∧ t < δ ∧ (q:ℝ)^2*t ≤ 1 := by
  -- BEGIN PROOF
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hb0 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < min r δ := Iio_mem_nhds (lt_min hr hd)
  have hb : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < min r δ :=
    hb0.filter_mono nhdsWithin_le_nhds
  have hc : Continuous (fun t : ℝ => (q : ℝ)^2 * t) := continuous_const.mul continuous_id
  have hq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (q : ℝ)^2 * t < 1 :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (show (q : ℝ)^2 * 0 < 1 by simp))
  filter_upwards [hp, hb, hq] with t ht htmin htq
  obtain ⟨htr, htδ⟩ := lt_min_iff.mp htmin
  exact ⟨ht, htr, htδ, htq.le⟩
  -- END PROOF

end LeanLibrary.MovingBarrier
