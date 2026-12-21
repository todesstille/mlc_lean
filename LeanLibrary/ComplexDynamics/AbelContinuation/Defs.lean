module

public import PaperLib.Dynamics.LocalHolomorphicDynamics.AbelFatou

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelContinuation

open Complex Function Filter Metric Set Topology Dynamics
open scoped Topology

def firstHit (h : ℂ → ℂ) (P : Set ℂ) (z : ℂ) : ℕ :=
  sInf {n : ℕ | h^[n] z ∈ P}

def backward (h Φ : ℂ → ℂ) (P : Set ℂ) (z : ℂ) :=
  Φ (h^[firstHit h P z] z) - firstHit h P z

structure Absorbed (h : ℂ → ℂ) (U P : Set ℂ) : Prop where
  domain : IsOpen U
  analytic : AnalyticOnNhd ℂ h U
  injective : InjOn h U
  invariant : MapsTo h U U
  entry : ∀ z ∈ U, ∃ n : ℕ, h^[n] z ∈ P

def Compatible (h Φ Ψ : ℂ → ℂ) (P : Set ℂ) : Prop :=
  ∀ z : ℂ, ∀ n : ℕ, h^[n] z ∈ P → Ψ z = Φ (h^[n] z) - n

end LeanLibrary.AbelContinuation
