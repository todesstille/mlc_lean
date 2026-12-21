module

public import LeanLibrary.ComplexDynamics.IsolatedParabolicCycle.Cycle
public import LeanLibrary.ComplexDynamics.IsolatedParabolicCycle.FiniteGap
public import LeanLibrary.ComplexDynamics.IsolatedParabolicCycle.SingleRadius
public import LeanLibrary.ComplexDynamics.IsolatedParabolicCycle.CommonRadius
public import LeanLibrary.ComplexDynamics.IsolatedParabolicCycle.NoSwitch
public import LeanLibrary.ComplexDynamics.IsolatedParabolicCycle.Stay
public import LeanLibrary.ComplexDynamics.IsolatedParabolicCycle.Union
public import LeanLibrary.ComplexDynamics.IsolatedParabolicCycle.Uniform

public section
noncomputable section

namespace LeanLibrary.IsolatedParabolicCycle

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift
open LeanLibrary.ParabolicIsolation

variable {c a : ℂ} {m : ℕ}

theorem isolated_cycle (h : UnitReturn c a m) :
    ∃ U, TrappingCover c m (cyclePoints c a m) U := by
  have hp := cycle_points_finite c a m
  obtain ⟨δ,hd,hg⟩ := finite_gap hp
  obtain ⟨r,hr,hl,hi⟩ := common_radius hp hd (fun _ hb =>
    single_radius hd (cycle_return h hb) (isolated_return (cycle_return h hb)))
  obtain ⟨ho,hu⟩ := union_open (cyclePoints c a m) hr
  refine ⟨_,hp,ho,hu,?_⟩
  intro x hx hh
  exact trapped_union (fun _ hb => (hi _ hb).1)
    (fun _ hb _ hz => stay_in_phase hz (hi _ hb).2 (fun _ hw => no_switch hl hg hb hw)) hx hh

end LeanLibrary.IsolatedParabolicCycle
