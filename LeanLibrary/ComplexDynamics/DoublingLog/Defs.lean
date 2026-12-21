module

public import LeanLibrary.ComplexDynamics.ExteriorCollar.Result
public import Mathlib.Analysis.Complex.Convex

@[expose] public section
noncomputable section

namespace LeanLibrary.DoublingLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar

def logStrip (T : ℝ) : Set ℂ := {w | -T < w.re ∧ w.re < 0}
def defect (L : ℂ → ℂ) (z : ℂ) := L (z^2) - 2*L z

structure Doubling (T : ℝ) (j L : ℂ → ℂ) : Prop where
  continuous : ContinuousOn L (collar T)
  ratio : ∀ z ∈ collar T, Complex.exp (L z) = j z / z
  exactStep : ∀ z ∈ collar (T/2), L (z^2) = 2*L z

end LeanLibrary.DoublingLog
