module

public import LeanLibrary.ComplexDynamics.SatelliteTangency.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.MilnorUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency

/-- A hyperbolic component of exact attracting period p. -/
def IsComponent (p : ℕ) (H : Set ℂ) : Prop := ∃ b ∈ locus p, H = region p b

def IsSatellite (p : ℕ) (H : Set ℂ) : Prop :=
  ∃ (d : ℕ) (K : Set ℂ), d < p ∧ IsComponent d K ∧ (closure K ∩ closure H).Nonempty

def RegularNear (F : ℂ → ℂ) (U : Set ℂ) : Prop :=
  (∀ l ∈ U, l ≠ 1 → deriv F l ≠ 0) ∧ (deriv F 1 = 0 → deriv (deriv F) 1 ≠ 0)

structure DiskChart (p : ℕ) (H : Set ℂ) (F : ℂ → ℂ) : Prop where
  inside : Uniformizes p H F
  homeo : ∃ e : closedDisk ≃ₜ closure H, ∀ x : closedDisk, (e x : ℂ) = F x
  boundary : ∃ e : (sphere (0 : ℂ) 1) ≃ₜ frontier H,
    ∀ x : sphere (0 : ℂ) 1, (e x : ℂ) = F x
  holomorphic : ∃ U : Set ℂ, IsOpen U ∧ closedDisk ⊆ U ∧ AnalyticOnNhd ℂ F U ∧ RegularNear F U
  root : deriv F 1 ≠ 0 ↔ IsSatellite p H
  multiplier : ∀ l ∈ closedDisk, l ≠ 1 →
    ∀ c ∈ closure H, (Realizes p c l ↔ F l = c)

end LeanLibrary.MilnorUniformization
