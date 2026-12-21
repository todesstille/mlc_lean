module

public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Defs

public section

namespace LeanLibrary.MovingFixedPoint

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier

theorem constant_varies {h : ℂ → ℂ} {L : ℂ → ℂ} {U : Set ℂ}
    (ho : IsOpen U) (hb : h ∈ baseClass) (ha : AnalyticOnNhd ℂ L U) (hm : MapsTo L U window) :
    Varies (fun _ => h) L U := by
  -- BEGIN PROOF
  refine ⟨ho, fun _ _ => hb, ha, hm, ?_⟩
  intro w hw
  have h₂ : w.2 ∈ ball (0 : ℂ) (1 / 2) := hw.2
  change AnalyticAt ℂ (h ∘ fun w : ℂ × ℂ => w.2) w
  exact ((base_data hb).analytic w.2 h₂).comp_of_eq analyticAt_snd rfl
  -- END PROOF

end LeanLibrary.MovingFixedPoint
