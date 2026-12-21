module

public import LeanLibrary.ComplexDynamics.ExternalPotential.Result
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
noncomputable section

namespace LeanLibrary.DirectMotion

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

def puncturedPlane : Set ℂ := {0}ᶜ

structure Motion (H : ℂ → ℂ) (F : unitInterval × ℂ → ℂ) : Prop where
  continuous : Continuous F
  start : ∀ w, F (0, w) = w
  finish : ∀ w, F (1, w) = H w
  injective : ∀ t, Injective (fun w => F (t,w))

def quotientPath (F : unitInterval × ℂ → ℂ) (p : unitInterval × puncturedPlane) : ℂ :=
  (F (p.1, p.2.val) - F (p.1, 0)) / p.2.val

def Direct (H : ℂ → ℂ) : Prop :=
  ∃ A : ℂ → ℂ, ContinuousOn A puncturedPlane ∧
    ∀ w ∈ puncturedPlane, Complex.exp (A w) = (H w - H 0) / w

end LeanLibrary.DirectMotion
