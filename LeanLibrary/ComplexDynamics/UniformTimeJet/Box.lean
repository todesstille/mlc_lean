module

public import LeanLibrary.ComplexDynamics.UniformTimeJet.Defs

public section

namespace LeanLibrary.UniformTimeJet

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

theorem real_box {B : ℂ × ℂ → Prop} (h : ∀ᶠ z in 𝓝 (0:ℂ × ℂ), B z) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t < r → ∀ v : ℂ, ‖v‖ < r → B ((t:ℂ),v) := by
  -- BEGIN PROOF
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r, hr, fun t ht htr v hv => hball ?_⟩
  rw [mem_ball_zero_iff, Prod.norm_def, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  exact max_lt htr hv
  -- END PROOF

end LeanLibrary.UniformTimeJet
