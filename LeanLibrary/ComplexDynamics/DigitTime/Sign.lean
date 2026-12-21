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

theorem real_orientation (m : ℝ) (u : ℂ) :
    ‖(|m| : ℝ) * oriented m u - 1‖ = ‖(m : ℂ) * u + 1‖ := by
  -- BEGIN PROOF
  by_cases hm : m < 0
  · rw [oriented, ite_eq_left hm, abs_of_neg hm, Complex.ofReal_neg]
    have he : -(m : ℂ) * u - 1 = -((m : ℂ) * u + 1) := by ring
    rw [he, norm_neg]
  · rw [oriented, ite_eq_right hm, abs_of_nonneg (le_of_not_gt hm), angleMirror]
    have he : (m : ℂ) * -conj u - 1 = -conj ((m : ℂ) * u + 1) := by
      simp only [map_add, map_mul, map_one, Complex.conj_ofReal]
      ring
    rw [he, norm_neg, Complex.norm_conj]
  -- END PROOF

end LeanLibrary.DigitTime
