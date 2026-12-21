module

public import LeanLibrary.ComplexDynamics.ReturnStep.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitionGerm

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep

variable {f : ℂ → ℂ} {V : Set ℂ}

def Adjacent (P : PetalData f V) (R : ℂ → ℂ) (k : ℕ) (y : ℂ) : Prop :=
  ∃ S : Set ℂ, IsOpen S ∧ y ∈ closure S ∧ ∀ z ∈ S, R (project P z) = project P (f^[k] z)

def CommutesAt (P : PetalData f V) (R : ℂ → ℂ) (n : ℕ) (a : ℂ) : Prop :=
  ∀ᶠ z in 𝓝 a, R (project P z) = project P (f^[n] z)

structure AnalyticRestriction (P : PetalData f V) (k : ℕ) (R : ℂ → ℂ) (U : Set ℂ) : Prop where
  positive : 0 < k
  analytic : AnalyticOnNhd ℂ R U
  representatives : ∀ x ∈ U, x ≠ 0 → ∃ y : ℂ, Crossing P k y ∧
    project P y = x ∧ Adjacent P R k y

end LeanLibrary.TransitionGerm
