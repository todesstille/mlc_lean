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

theorem digit_width {m r W K : ℝ} {u : ℂ} (h : SectorTime m u r)
    (hw : W = ((oriented m u)⁻¹).re - K) : |m| - clockLoss r K ≤ W - 3/2 := by
  -- BEGIN PROOF
  unfold clockLoss
  linarith [h.lower]
  -- END PROOF

end LeanLibrary.DigitTime
