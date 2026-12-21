module

public import LeanLibrary.ComplexDynamics.FiniteCriticalLift.Defs

public section

namespace LeanLibrary.FiniteCriticalLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep

theorem empty_schedule {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a x : ℂ} (ha : LeftPoint P a)
    (hx : project P a = x) : Schedule P R a x 0 (fun _ => 0) := by
  -- BEGIN PROOF
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i hi
    have he : i = 0 := by omega
    subst i
    simpa only [iterate_zero_apply] using And.intro ha hx
  · intro i hi
    omega
  · intro j hj
    have he : j = 0 := by omega
    subst j
    rw [iterate_zero_apply]
    exact ⟨P.domain ha.1, by simpa only [mem_singleton_iff] using left_nonzero ha⟩
  -- END PROOF

end LeanLibrary.FiniteCriticalLift
