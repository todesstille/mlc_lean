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

theorem inverse_real {a : ℂ} {q E : ℝ} (h : ‖a⁻¹ - (q : ℂ)‖ ≤ E) : q - E ≤ (a⁻¹).re := by
  -- BEGIN PROOF
  have hb := (Complex.abs_re_le_norm (a⁻¹ - (q : ℂ))).trans h
  rw [Complex.sub_re, Complex.ofReal_re] at hb
  linarith [neg_le_abs ((a⁻¹).re - q)]
  -- END PROOF

end LeanLibrary.DigitTime
