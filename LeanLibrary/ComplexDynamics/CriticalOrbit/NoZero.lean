module

public import LeanLibrary.ComplexDynamics.CriticalOrbit.Defs

public section

namespace LeanLibrary.CriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalPetal

theorem nonzero_petal {h φ : ℂ → ℂ} (r : Represents h φ) (hc : criticalPoint φ ∉ petal) {w : ℂ} (hw : w ∈ petal) :
    w ≠ 0 ∧ w ∈ φ '' domainV ∧ AnalyticAt ℂ h w ∧ deriv h w ≠ 0 := by
  -- BEGIN PROOF
  have hmem := (advance r.normal r.equation hw).1
  obtain ⟨han, hcrit⟩ := only_critical r hmem
  exact ⟨(disk_description.mp hw).1, hmem, han, fun hd => hc (hcrit.mp hd ▸ hw)⟩
  -- END PROOF

end LeanLibrary.CriticalOrbit
