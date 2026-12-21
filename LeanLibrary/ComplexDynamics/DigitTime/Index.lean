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

theorem index_positive {m r : ℝ} (hm : Large r m) : 0 < |m| ∧ (m : ℂ) ≠ 0 := by
  -- BEGIN PROOF
  have hp : 0 < ‖(m : ℂ)‖ := by linarith [hm.big]
  exact ⟨by simpa only [Complex.norm_real, Real.norm_eq_abs] using hp,
    norm_pos_iff.mp hp⟩
  -- END PROOF

end LeanLibrary.DigitTime
