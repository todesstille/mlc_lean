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

theorem positive_sector {q : ℝ} {a : ℂ} (hq : 0 < q) (ha : ‖(q : ℂ) * a - 1‖ < 1/4) :
    a ≠ 0 ∧ |a.im| ≤ a.re ∧ 1/2 ≤ q * ‖a‖ := by
  -- BEGIN PROOF
  have hre := (abs_lt.mp ((Complex.abs_re_le_norm ((q : ℂ)*a - 1)).trans_lt ha)).1
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.one_re] at hre
  have him := (Complex.abs_im_le_norm ((q : ℂ)*a - 1)).trans_lt ha
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.one_im, sub_zero, abs_mul, abs_of_pos hq] at him
  have hb : (3/4 : ℝ) < q * a.re := by linarith
  refine ⟨?_, le_of_mul_le_mul_left (by linarith) hq, ?_⟩
  · intro he
    rw [he, Complex.zero_re, mul_zero] at hb
    norm_num at hb
  · have hh := mul_le_mul_of_nonneg_left (Complex.re_le_norm a) hq.le
    linarith
  -- END PROOF

end LeanLibrary.DigitTime
