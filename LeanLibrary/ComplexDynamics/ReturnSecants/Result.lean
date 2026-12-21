module

public import LeanLibrary.ComplexDynamics.ReturnSecants.Product
public import LeanLibrary.ComplexDynamics.ReturnSecants.Diagonal
public import LeanLibrary.ComplexDynamics.ReturnSecants.Analytic
public import LeanLibrary.ComplexDynamics.ReturnSecants.Power
public import LeanLibrary.ComplexDynamics.ReturnSecants.Center
public import LeanLibrary.ComplexDynamics.ReturnSecants.Local

public section
noncomputable section

namespace LeanLibrary.ReturnSecants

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

variable {P Z : ℂ → ℂ} {n q : ℕ} {c x : ℂ}

theorem secant_germ (h : MovingReturn n q c x P Z) :
    AnalyticAt ℂ (movingFactor n P Z) 0 ∧ movingFactor n P Z 0 = 1 ∧
    (∀ᶠ t in 𝓝 (0:ℂ), movingFactor n P Z (t,0) = (1+t)^q) ∧
    (∀ᶠ t in 𝓝 (0:ℂ), ∀ v, movingMap n P Z t v = v * movingFactor n P Z (t,v)) := by
  have he := factor_at_zero h (fun _ => secant_diagonal n _ _)
  exact ⟨secant_analytic h.param h.mark n,he.self_of_nhds.trans (by simp),he,
    map_factor h (fun _ => secant_difference n _)⟩

theorem jump_analytic (h : MovingReturn n q c x P Z) :
    AnalyticAt ℂ (jumpMap n q P Z) 0 := by
  obtain ⟨ha,hb,_⟩ := secant_germ h
  have hp := (power_jump_germ q).1
  rw [← hb] at hp
  exact hp.comp ha

end LeanLibrary.ReturnSecants
