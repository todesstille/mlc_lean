module

public import LeanLibrary.ComplexDynamics.ParabolicPostclosure.Compact
public import LeanLibrary.ComplexDynamics.ParabolicPostclosure.Cover
public import LeanLibrary.ComplexDynamics.ParabolicPostclosure.Split
public import LeanLibrary.ComplexDynamics.ParabolicPostclosure.Disjoint
public import LeanLibrary.ComplexDynamics.ParabolicPostclosure.Radii
public import LeanLibrary.ComplexDynamics.ParabolicPostclosure.Finite
public import LeanLibrary.ComplexDynamics.ParabolicPostclosure.NoCritical

public section
noncomputable section

namespace LeanLibrary.ParabolicPostclosure

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk

variable {c a : ℂ} {m : ℕ} {U : Set ℂ}

theorem separated_away (h : UnitReturn c a m) (ho : IsOpen U) (hu : cyclePoints c a m ⊆ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ juliaBoundary c \ U, freeDisk c x R := by
  obtain ⟨hi,k,hp⟩ := parabolic_critical h
  have hk := phase_compact (continuous_quadraticMap c) hp
  have hj : IsCompact (juliaBoundary c \ U) := (boundary_compact c).diff ho
  exact free_away hk hj (phase_away hu hi (fun _ hz => phase_split hz))
    (phase_covers a h.positive k)

end LeanLibrary.ParabolicPostclosure
