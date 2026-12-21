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

theorem moving_nonzero {n q : ℕ} {P Z : ℂ → ℂ} {c x : ℂ} (h : MovingReturn n q c x P Z) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t < r → ∀ v : ℂ, ‖v‖ < r → v ≠ 0 →
      movingMap n P Z t v ≠ 0 := by
  -- BEGIN PROOF
  obtain ⟨ha, h0, _, hmap⟩ := secant_germ h
  have hn : ∀ᶠ w : ℂ × ℂ in 𝓝 0, movingFactor n P Z w ≠ 0 :=
    ha.continuousAt.eventually_ne (by rw [h0]; exact one_ne_zero)
  have ht : Tendsto (Prod.fst : ℂ × ℂ → ℂ) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt
  have he : ∀ᶠ w : ℂ × ℂ in 𝓝 0, w.2 ≠ 0 → movingMap n P Z w.1 w.2 ≠ 0 := by
    filter_upwards [hn, ht.eventually hmap] with w hw hm hv
    rw [hm w.2]
    exact mul_ne_zero hv (by simpa only [Prod.mk.eta] using hw)
  exact real_box he
  -- END PROOF

end LeanLibrary.MovingBarrier
