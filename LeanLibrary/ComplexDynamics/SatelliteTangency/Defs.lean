module

public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteTangency

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

/-- A boundary arc parametrized by angle in radians. It extends
holomorphically to complex time near zero. -/
def arc (F : ℂ → ℂ) (l t : ℂ) := F (l * Complex.exp (t * Complex.I))

def Unfolds (p : ℕ) (c z : ℂ) (m : ℂ → ℂ) : Prop :=
  ∀ V ∈ 𝓝 z, ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ y ∈ V,
    minimalPeriod (quadraticMap (c+t)) y = p ∧ value p (c+t,y) = m t

structure TangentArcs (p q : ℕ) (a b c : ℂ) (k : ℕ) (X Y : ℂ → ℂ) : Prop where
  left : AnalyticAt ℂ X 0
  right : AnalyticAt ℂ Y 0
  base : X 0 = c ∧ Y 0 = c
  traces : ∀ t : ℝ, X t ∈ frontier (region p a) ∧ Y t ∈ frontier (region q b)
  regular : deriv X 0 ≠ 0 ∧ deriv Y 0 ≠ 0
  tangent : (k : ℂ)^2 * deriv Y 0 = -deriv X 0

end LeanLibrary.SatelliteTangency
