module

public import LeanLibrary.ComplexDynamics.PeriodicLift.Segment
public import LeanLibrary.ComplexDynamics.PeriodicLift.Last
public import LeanLibrary.ComplexDynamics.PeriodicLift.Close
public import LeanLibrary.ComplexDynamics.PeriodicLift.Chain
public import LeanLibrary.ComplexDynamics.PeriodicLift.Cancel
public import LeanLibrary.ComplexDynamics.PeriodicLift.Physical
public import LeanLibrary.ComplexDynamics.PeriodicLift.Time
public import LeanLibrary.ComplexDynamics.PeriodicLift.Nonzero
public import LeanLibrary.ComplexDynamics.PeriodicLift.Regular

public section
noncomputable section

namespace LeanLibrary.PeriodicLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift

variable {f R : ℂ → ℂ} {U V : Set ℂ} {P : PetalData f V} {x a : ℂ} {k n t : ℕ}

theorem multiplier_identity (hr : AnalyticRestriction P k R U) (h : Returns R U x n)
    (ha : LeftPoint P a) (hx : project P a = x) (hp : Passage P R a n t) (hf : f^[t] a = a) :
    deriv (f^[t]) a = deriv (R^[n]) x := by
  obtain ⟨hl,hd⟩ := project_regular P ha.1
  have hb : AnalyticAt ℂ (R^[n]) (project P a) := by
    rw [hx]
    exact segment_analytic hr.analytic (return_segment h)
  have he := germ_chain_rule (physical_return_analytic hp) hb hl hf hp.germ
  rw [hx] at he
  exact cancel_coordinate hd he

theorem periodic_lift (hr : AnalyticRestriction P k R U) (h : Returns R U x n) :
    ∃ a t, LiftedReturn P R x a n t := by
  cases n with
  | zero => exact (Nat.not_lt_zero 0 h.positive).elim
  | succ n =>
    obtain ⟨y,hc,hp,hg,hx⟩ := last_transition hr h
    obtain ⟨s,hs,hf⟩ := close_passage hr h hc hp hg hx
    exact ⟨f^[k] y,s,hc.finish,hx,hs,h.positive.trans_le hs.count,hf,
      multiplier_identity hr h hc.finish hx hs hf⟩

theorem finite_and_periodic (hr : AnalyticRestriction P k R U) :
    (∀ n : ℕ, (∀ i < n, R^[i] criticalValue ∈ U \ {0}) →
      ∃ T, Schedule P R criticalValue criticalValue n T) ∧
    (∀ x n, Returns R U x n → ∃ a t, LiftedReturn P R x a n t) := by
  refine ⟨?_,fun _ _ h => periodic_lift hr h⟩
  intro l hl
  obtain ⟨S,hS,_⟩ := critical_lift (restricted_of_analytic hr) hl
  exact ⟨S,hS⟩

end LeanLibrary.PeriodicLift
