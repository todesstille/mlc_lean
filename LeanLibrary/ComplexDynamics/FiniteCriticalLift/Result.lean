module

public import LeanLibrary.ComplexDynamics.FiniteCriticalLift.Empty
public import LeanLibrary.ComplexDynamics.FiniteCriticalLift.Old
public import LeanLibrary.ComplexDynamics.FiniteCriticalLift.New
public import LeanLibrary.ComplexDynamics.FiniteCriticalLift.Steps
public import LeanLibrary.ComplexDynamics.FiniteCriticalLift.Path
public import LeanLibrary.ComplexDynamics.FiniteCriticalLift.Available
public import LeanLibrary.ComplexDynamics.FiniteCriticalLift.Build
public import LeanLibrary.ComplexDynamics.FiniteCriticalLift.Strict
public import LeanLibrary.ComplexDynamics.FiniteCriticalLift.Total
public import LeanLibrary.ComplexDynamics.FiniteCriticalLift.Substitute

public section
noncomputable section

namespace LeanLibrary.FiniteCriticalLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep

variable {f R : ℂ → ℂ} {V U : Set ℂ} {P : PetalData f V} {a x : ℂ} {n k d : ℕ} {T : ℕ → ℕ}

theorem extend_schedule (h : Schedule P R a x n T) (hd : ValidStep P R (f^[T n] a) d) :
    Schedule P R a x (n+1) (extendTime T n d) := by
  obtain ⟨hz,hm⟩ := keep_marks h d
  refine ⟨hz,?_,extend_steps h hd,extend_path h hd⟩
  intro i hi
  by_cases hb : i ≤ n
  · exact hm i hb
  · have he : i = n+1 := by omega
    subst i
    exact next_mark h hd

theorem finite_lift (hr : Restricted P k R U) (ha : LeftPoint P a) (hx : project P a = x)
    (hu : ∀ i < n, R^[i] x ∈ U \ {0}) : ∃ T, Schedule P R a x n T := by
  refine build_schedule (empty_schedule ha hx) ?_ n hu
  intro j S h ht
  obtain ⟨l,hl⟩ := next_step h hr ht
  exact ⟨_,extend_schedule h hl⟩

/-- Finite critical lifting, conditional only on the indicated petal and transition data. -/
theorem critical_lift (hr : Restricted P k R U)
    (hu : ∀ i < n, R^[i] criticalValue ∈ U \ {0}) :
    ∃ T, Schedule P R criticalValue criticalValue n T ∧
      (∀ i j : ℕ, i < j → j ≤ n → T i < T j) ∧
      (∀ j ≤ n, j * (P.width - 3/2) ≤ (T j : ℝ)) := by
  obtain ⟨ha,hx⟩ := left_value P
  obtain ⟨S,h⟩ := finite_lift hr ha hx hu
  exact ⟨S,h,fun _ _ hij hj => strict_times h hij hj,fun _ hj => time_lower h hj⟩

end LeanLibrary.FiniteCriticalLift
