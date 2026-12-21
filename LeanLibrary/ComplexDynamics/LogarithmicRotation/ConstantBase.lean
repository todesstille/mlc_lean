module

public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Defs

public section

namespace LeanLibrary.LogarithmicRotation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint

theorem constant_base {h : ℂ → ℂ} (hh : h ∈ baseClass) (r : ℝ) : HolomorphicBase (fun _ => h) r := by
  -- BEGIN PROOF
  refine ⟨fun _ _ => hh, ?_⟩
  intro w hw
  have h₂ : w.2 ∈ ball (0 : ℂ) (1 / 2) := hw.2
  change AnalyticAt ℂ (h ∘ fun w : ℂ × ℂ => w.2) w
  exact ((base_data hh).analytic w.2 h₂).comp_of_eq analyticAt_snd rfl
  -- END PROOF

end LeanLibrary.LogarithmicRotation
