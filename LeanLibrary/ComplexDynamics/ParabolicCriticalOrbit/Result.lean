module

public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.Petals
public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.Chart
public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.PetalOpen
public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.PetalLimit
public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.OpenVisits
public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.Inside
public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.Invariant
public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.All

public section
noncomputable section

namespace LeanLibrary.ParabolicCriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots

variable {c a : ℂ} {m : ℕ}

theorem parabolic_critical (h : UnitReturn c a m) :
    (∀ n : ℕ, (quadraticMap c)^[n] 0 ∈ interior (filled c)) ∧
      ∃ k : ℕ, phase (quadraticMap c) a m k := by
  obtain ⟨ν,ht⟩ := return_petals h
  obtain ⟨u,⟨C⟩⟩ := return_chart ht
  obtain ⟨k,hk,hp⟩ := critical_entry C h.positive
  have hm := (visits_invariant h.positive (petal_returns C)).2
  have ho := visits_open (continuous_quadraticMap c) (chart_petal_open C)
  exact ⟨all_interior ho (visits_inside h.positive (chart_converges C)) ⟨k,hk⟩ hm, k,hp⟩

end LeanLibrary.ParabolicCriticalOrbit
