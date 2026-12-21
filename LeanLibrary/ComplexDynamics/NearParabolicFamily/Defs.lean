module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Result
public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Result
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section
noncomputable section

namespace LeanLibrary.NearParabolicFamily

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

def Qzero (z : ℂ) : ℂ := z + (27/16)*z^2

def baseClass : Set (ℂ → ℂ) := insert Qzero analyticClass

def slopeMap (h : ℂ → ℂ) := dslope h 0

def twist (h : ℂ → ℂ) (l z : ℂ) := h (l*z)

structure BaseData (h : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ h (ball 0 (1/2))
  bounded : ∀ z ∈ ball (0 : ℂ) (1/2), ‖h z‖ ≤ 648
  zero : h 0 = 0
  tangent : deriv h 0 = 1
  coefficient : 2 ≤ ‖deriv (deriv h) 0‖ ∧ ‖deriv (deriv h) 0‖ ≤ 7

end LeanLibrary.NearParabolicFamily
