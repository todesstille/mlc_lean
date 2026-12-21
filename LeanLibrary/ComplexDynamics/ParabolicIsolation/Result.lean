module

public import LeanLibrary.ComplexDynamics.ParabolicIsolation.OutsideBound
public import LeanLibrary.ComplexDynamics.ParabolicIsolation.Open
public import LeanLibrary.ComplexDynamics.ParabolicIsolation.Threshold
public import LeanLibrary.ComplexDynamics.ParabolicIsolation.Forward
public import LeanLibrary.ComplexDynamics.ParabolicIsolation.Filled
public import LeanLibrary.ComplexDynamics.ParabolicIsolation.Escape
public import LeanLibrary.ComplexDynamics.ParabolicIsolation.Boundary

public section
noncomputable section

namespace LeanLibrary.ParabolicIsolation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift

variable {c a : ℂ} {m : ℕ}

theorem isolated_return (h : UnitReturn c a m) :
    ∃ r : ℝ, 0 < r ∧ trappedAt c a m r := by
  obtain ⟨ν,hν⟩ := return_petals h
  obtain ⟨A,hA,r,hr,hd⟩ := parabolic_drift hν
  obtain ⟨T,ht,hi,hn⟩ := petal_threshold (a := a) hν.pos hA hr
    (fun _ hz => scale_outside hν.pos hA hr hz)
  have ho := high_open (a := a) hν.pos hA ht
  have hf := invariant_inside h.positive ho hi (high_invariant hi hn hd)
  refine ⟨r,hr,?_⟩
  intro x hx hh
  by_contra he
  exact boundary_forbids (m := m) hx hf (enter_high hd he hh T)

end LeanLibrary.ParabolicIsolation
