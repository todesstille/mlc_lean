module

public import LeanLibrary.ComplexDynamics.TwistedDomains.Defs

public section

namespace LeanLibrary.TwistedDomains

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation

theorem preimage_model {h φ : ℂ → ℂ} (r : Represents h φ)
    (ht : ∀ z : ℂ, ‖z‖ ≤ 1/10 → diskParam z ∈ ball (0 : ℂ) (1/3))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) (4/27)) :
    ∃ z ∈ ball (0 : ℂ) (1/3), φ z = w ∧ h w = model z := by
  -- BEGIN PROOF
  have hw' := mem_ball_zero_iff.mp hw
  have hn : ‖-w/2‖ ≤ 2/27 := by
    rw [norm_div, norm_neg]
    norm_num
    linarith
  obtain ⟨x, hx, he⟩ := small_preimage (normal_schlicht r.normal) hn
  have hdom := diskParam_geometry.2.2 (mem_ball_zero_iff.mpr (by linarith : ‖x‖ < 1))
  have hφ : φ (diskParam x) = w := by
    unfold normalized at he
    linear_combination (-2 : ℂ) * he
  refine ⟨diskParam x, ht x hx, hφ, ?_⟩
  have hmodel := r.equation hdom
  change h (φ (diskParam x)) = model (diskParam x) at hmodel
  simpa only [hφ] using hmodel
  -- END PROOF

end LeanLibrary.TwistedDomains
