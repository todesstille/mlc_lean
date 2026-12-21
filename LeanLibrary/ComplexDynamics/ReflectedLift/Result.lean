module

public import LeanLibrary.ComplexDynamics.ReflectedLift.Iterate
public import LeanLibrary.ComplexDynamics.ReflectedLift.Point
public import LeanLibrary.ComplexDynamics.ReflectedLift.Nonzero
public import LeanLibrary.ComplexDynamics.ReflectedLift.Value
public import LeanLibrary.ComplexDynamics.ReflectedLift.Transfer
public import LeanLibrary.ComplexDynamics.ReflectedLift.Return
public import LeanLibrary.ComplexDynamics.ReflectedLift.Path
public import LeanLibrary.ComplexDynamics.ReflectedLift.Derivative
public import LeanLibrary.ComplexDynamics.ReflectedLift.Multiplier
public import LeanLibrary.ComplexDynamics.ReflectedLift.Mark
public import LeanLibrary.ComplexDynamics.ReflectedLift.Clock

public section
noncomputable section

namespace LeanLibrary.ReflectedLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift
open LeanLibrary.PeriodicLift LeanLibrary.SectorReflection
open scoped ComplexConjugate

variable {f R : ℂ → ℂ} {U V : Set ℂ} {P : PetalData f V} {x a : ℂ} {k n : ℕ}

theorem reflected_periodic (hr : AnalyticRestriction P k R U)
    (h : Returns (mirror R) (reflectSet U) x n) :
    ∃ a t, ReflectedReturn f R (project P) V P.width x a n t := by
  have ho := positive_orbit h.orbit (mirror_iterate R) (fun _ => reflect_domain)
  have hpos := positive_return h ho (mirror_iterate R n)
  obtain ⟨z,t,hz⟩ := periodic_lift hr hpos
  have hf := iterate_multiplier (physical_return_analytic hz.passage) (mirror_iterate f t)
  have hd := iterate_multiplier (segment_analytic hr.analytic (return_segment hpos)) (mirror_iterate R n)
  refine ⟨conj z,t,hz.positive,hz.passage.count,hz.passage.time,?_,
    mirror_segment hz.passage.path (fun i => orbit_conj f i z) (fun _ => reflect_domain),
    ?_,reflected_multiplier hz hf hd⟩
  · simp [mirror,hz.projects]
  · rw [orbit_conj,hz.closed]

theorem reflected_critical (hr : AnalyticRestriction P k R U)
    (h : ∀ i < n, (mirror R)^[i] criticalValue ∈ reflectSet U \ {0}) :
    ∃ T, ReflectedOrbit f R (project P) V P.width n T := by
  have ho := positive_orbit h (mirror_iterate R) (fun _ => reflect_domain)
  rw [value_real] at ho
  obtain ⟨S,hs⟩ := (finite_and_periodic hr).1 n ho
  have hv := mirror_segment hs.path (fun i => orbit_conj f i criticalValue)
    (fun _ => reflect_domain)
  rw [value_real] at hv
  exact ⟨S,hs.start,reflected_marks hs value_real (mirror_iterate f) (mirror_iterate R),
    schedule_steps hs,hv⟩

end LeanLibrary.ReflectedLift
