module

public import LeanLibrary.ComplexDynamics.LowerSections.Result
public import LeanLibrary.ComplexDynamics.DigitChart.Result

@[expose] public section
noncomputable section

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

def oriented (m : ℝ) (u : ℂ) := if m < 0 then u else angleMirror u
def clockLoss (r K : ℝ) := 2 * errDigit r + K + 3/2

structure SectorTime (m : ℝ) (u : ℂ) (r : ℝ) : Prop where
  nonzero : oriented m u ≠ 0
  cone : |(oriented m u).im| ≤ (oriented m u).re
  rotation : ‖(oriented m u)⁻¹ - (|m| : ℝ)‖ ≤ 2 * errDigit r
  lower : |m| - 2 * errDigit r ≤ ((oriented m u)⁻¹).re

end LeanLibrary.DigitTime
