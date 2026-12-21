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

theorem multiply_error {m u : ℂ} {E : ℝ} (hm : m ≠ 0)
    (hu : ‖u + m⁻¹‖ ≤ E / ‖m‖^2) :
    ‖m*u + 1‖ ≤ E / ‖m‖ := by
  -- BEGIN PROOF
  have hn : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have he : m * (u + m⁻¹) = m * u + 1 := by rw [mul_add, mul_inv_cancel₀ hm]
  rw [← he, norm_mul]
  calc
    ‖m‖ * ‖u + m⁻¹‖ ≤ ‖m‖ * (E / ‖m‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hu hn.le
    _ = E / ‖m‖ := by field_simp [hn.ne']
  -- END PROOF

end LeanLibrary.DigitTime
