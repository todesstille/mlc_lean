module

public import LeanLibrary.ComplexDynamics.LowerSections.Sections
public import LeanLibrary.ComplexDynamics.LowerSections.Value
public import LeanLibrary.ComplexDynamics.LowerSections.Return
public import LeanLibrary.ComplexDynamics.LowerSections.Path
public import LeanLibrary.ComplexDynamics.LowerSections.Contact
public import LeanLibrary.ComplexDynamics.LowerSections.Boundary
public import LeanLibrary.ComplexDynamics.LowerSections.Nontrivial
public import LeanLibrary.ComplexDynamics.LowerSections.Time

public section
noncomputable section

namespace LeanLibrary.LowerSections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift
open LeanLibrary.PeriodicLift LeanLibrary.ConnectedTransition

variable {f R : ℂ → ℂ} {V B C U : Set ℂ} {P : PetalData f V} {k n : ℕ} {s x : ℂ}

theorem connected_lower (h : LowerData P k B C s) : ConnectedPiece P k (B ∪ C) := by
  obtain ⟨hl,hn⟩ := external_limit h
  refine ⟨h.positive,pieces_connected h.bottom h.middle h.meets,limit_nontrivial hl hn,?_⟩
  intro z hz
  obtain ⟨ha,hb⟩ := h.position z hz
  obtain ⟨hd,hf⟩ := return_left h hz
  exact ⟨ha,hb,full_segment hd hf,hf⟩

theorem lower_restriction (h : LowerData P k B C s)
    (g : Projected P k (B ∪ C) R U) : AnalyticRestriction P k R U :=
  connected_restriction (connected_lower h) g

theorem lower_periodic (h : LowerData P k B C s)
    (g : Projected P k (B ∪ C) R U) (hx : Returns R U x n) :
    ∃ a t, LiftedReturn P R x a n t :=
  periodic_lift (lower_restriction h g) hx

theorem lower_critical (h : LowerData P k B C s)
    (g : Projected P k (B ∪ C) R U) (hu : ∀ i < n, R^[i] criticalValue ∈ U \ {0}) :
    ∃ T, Schedule P R criticalValue criticalValue n T :=
  (finite_and_periodic (lower_restriction h g)).1 n hu

end LeanLibrary.LowerSections
