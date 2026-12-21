module

public import LeanLibrary.ComplexDynamics.CriticalOrbit.Defs

public section

namespace LeanLibrary.CriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalPetal

theorem point_outside {h φ : ℂ → ℂ} (r : Represents h φ) (hv : height criticalValue = 27/2) :
    criticalPoint φ ∉ petal := by
  -- BEGIN PROOF
  intro hp
  have ha := (advance r.normal r.equation hp).2
  rw [(simple_critical r).2.1, hv] at ha
  change (27 : ℝ) / 2 ≤ height (criticalPoint φ) at hp
  linarith
  -- END PROOF

end LeanLibrary.CriticalOrbit
