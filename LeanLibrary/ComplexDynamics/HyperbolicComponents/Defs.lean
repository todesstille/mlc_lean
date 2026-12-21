module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Regularity
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Analysis.Convex.Contractible

/-!
# Exact periods, marked cycles and the multiplier projection

We work in the parameter plane. The marked pair (c,z) is used for
compactness. The multiplier on the parameter plane does not depend on
which point of the attracting cycle is marked.
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

def disk : Set ℂ := ball 0 1

/-- Multiplier of the p-return. No periodicity is required for evaluation. -/
def value (p : ℕ) (w : ℂ × ℂ) : ℂ := deriv ((quadraticMap w.1)^[p]) w.2

structure Attracts (p : ℕ) (c z : ℂ) : Prop where
  pos : 0 < p
  period : minimalPeriod (quadraticMap c) z = p
  attracting : ‖value p (c,z)‖ < 1

def locus (p : ℕ) : Set ℂ := {c | ∃ z, Attracts p c z}

/-- The component containing the base parameter, empty for an invalid base. -/
def region (p : ℕ) (c : ℂ) : Set ℂ := connectedComponentIn (locus p) c

/-- The extension by zero is a convention. All multiplier conclusions
on parameters require membership in the period locus. -/
def mu (p : ℕ) (c : ℂ) : ℂ := by
  classical
  exact if h : ∃ z, Attracts p c z then value p (c,h.choose) else 0

theorem mu_mem (p : ℕ) {c : ℂ} (h : c ∈ locus p) : mu p c ∈ disk := by
  classical
  change ∃ z, Attracts p c z at h
  simpa only [mu, dite_eq_left h, disk, mem_ball, dist_zero_right] using h.choose_spec.attracting

def projection (p : ℕ) (x : locus p) : disk := ⟨mu p x, mu_mem p x.property⟩

/-- Marked points of exact period p over a multiplier set K. -/
def marked (p : ℕ) (K : Set ℂ) : Set (ℂ × ℂ) :=
  {w | minimalPeriod (quadraticMap w.1) w.2 = p ∧ value p w ∈ K}

/-- An analytic isomorphism using the actual multiplier and a parameter
inverse. Both maps have ambient complex derivatives on their open domains. -/
structure Uniformizes (p : ℕ) (H : Set ℂ) (g : ℂ → ℂ) : Prop where
  domain : IsOpen H
  locus_subset : H ⊆ locus p
  forward : MapsTo (mu p) H disk
  backward : MapsTo g disk H
  left : LeftInvOn g (mu p) H
  right : LeftInvOn (mu p) g disk
  analytic : AnalyticOnNhd ℂ (mu p) H
  inverse : AnalyticOnNhd ℂ g disk
  regular : ∀ c ∈ H, deriv (mu p) c ≠ 0
  inverse_regular : ∀ l ∈ disk, deriv g l ≠ 0

end LeanLibrary.HyperbolicComponents
