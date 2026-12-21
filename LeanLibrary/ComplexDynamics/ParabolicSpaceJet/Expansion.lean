module

public import LeanLibrary.ComplexDynamics.ParabolicSpaceJet.Defs

public section

namespace LeanLibrary.ParabolicSpaceJet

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

theorem factor_at_time_zero {n q : ℕ} {P Z : ℂ → ℂ} {c x : ℂ} (h : RepellingApproach n q c x P Z) :
    ∃ B : ℂ → ℂ, ContinuousAt B 0 ∧ B 0 ≠ 0 ∧
      ∀ᶠ v in 𝓝 (0:ℂ), movingFactor n P Z (0,v) = 1 + v^q * B v := by
  -- BEGIN PROOF
  obtain ⟨_, g, hg, hg0, he⟩ :=
    Dynamics.hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mp h.petals
  have hc : Continuous (fun v : ℂ => x + v) := continuous_const.add continuous_id
  have hs : Tendsto (fun v : ℂ => x + v) (𝓝 0) (𝓝 x) := by
    simpa only [add_zero] using hc.tendsto 0
  refine ⟨fun v => g (x + v), ?_, by simpa only [add_zero] using hg0, ?_⟩
  · simpa only [ContinuousAt, add_zero, Function.comp_def] using hg.continuousAt.tendsto.comp hs
  obtain ⟨_, hzero, _, hfactor⟩ := secant_germ h.toMovingReturn
  have hm := hfactor.self_of_nhds
  filter_upwards [hs.eventually he] with v hv
  by_cases hv0 : v = 0
  · subst v
    rw [show movingFactor n P Z (0, 0) = 1 from hzero, zero_pow h.order.ne', zero_mul, add_zero]
  · apply mul_left_cancel₀ hv0
    have hm' := hm v
    rw [movingMap, h.base, h.start] at hm'
    change (quadraticMap c)^[n] (x + v) - (x + v) = (x + v - x) ^ (q + 1) * g (x + v) at hv
    rw [add_sub_cancel_left, pow_succ] at hv
    linear_combination hv - hm'
  -- END PROOF

end LeanLibrary.ParabolicSpaceJet
