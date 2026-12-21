module

public import LeanLibrary.ComplexDynamics.DigitTime.Defs

public section

namespace LeanLibrary.DigitTime

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift
open LeanLibrary.PeriodicLift LeanLibrary.ConnectedTransition
open LeanLibrary.DigitChart LeanLibrary.SectorReflection LeanLibrary.ReflectedLift
open scoped ComplexConjugate

theorem reciprocal_loss {q E : ℝ} {a : ℂ} (hq : 0 < q) (hn : a ≠ 0) (hl : 1/2 ≤ q * ‖a‖)
    (he : ‖(q : ℂ)*a - 1‖ ≤ E/q) :
    ‖a⁻¹ - (q : ℂ)‖ ≤ 2 * E := by
  -- BEGIN PROOF
  have heq : (a⁻¹ - (q : ℂ)) * a = -((q : ℂ) * a - 1) := by
    rw [sub_mul, inv_mul_cancel₀ hn, neg_sub]
  have hnorm := congrArg norm heq
  rw [norm_mul, norm_neg] at hnorm
  have hu := (le_div_iff₀ hq).mp he
  rw [← hnorm] at hu
  have hl' := mul_le_mul_of_nonneg_left hl (norm_nonneg (a⁻¹ - (q : ℂ)))
  calc
    ‖a⁻¹ - (q : ℂ)‖ = 2 * (‖a⁻¹ - (q : ℂ)‖ * (1 / 2)) := by ring
    _ ≤ 2 * (‖a⁻¹ - (q : ℂ)‖ * (q * ‖a‖)) :=
      mul_le_mul_of_nonneg_left hl' (by norm_num)
    _ = 2 * ((‖a⁻¹ - (q : ℂ)‖ * ‖a‖) * q) := by ring
    _ ≤ 2 * E := mul_le_mul_of_nonneg_left hu (by norm_num)
  -- END PROOF

end LeanLibrary.DigitTime
