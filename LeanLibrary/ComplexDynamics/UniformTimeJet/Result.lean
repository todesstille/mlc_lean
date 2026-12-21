module

public import LeanLibrary.ComplexDynamics.UniformTimeJet.Axis
public import LeanLibrary.ComplexDynamics.UniformTimeJet.Uniform
public import LeanLibrary.ComplexDynamics.UniformTimeJet.Polynomial
public import LeanLibrary.ComplexDynamics.UniformTimeJet.Compose
public import LeanLibrary.ComplexDynamics.UniformTimeJet.Box

public section
noncomputable section

namespace LeanLibrary.UniformTimeJet

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants

theorem time_jet {n q : ℕ} {P Z : ℂ → ℂ} {c x : ℂ}
    (h : MovingReturn n q c x P Z) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 0, ‖jumpMap n q P Z z - jumpMap n q P Z (0,z.2) -
      (q:ℂ)^2*z.1‖ ≤ ε*‖z.1‖ := by
  have ha := jump_analytic h
  exact time_remainder ha (axis_differential ha
    (axis_jump (secant_germ h).2.2.1 (time_model q))) he

end LeanLibrary.UniformTimeJet
