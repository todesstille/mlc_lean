module

public import LeanLibrary.ComplexDynamics.ClosedComponents.Defs

public section

namespace LeanLibrary.ClosedComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles

theorem cyclic_value {p : ℕ} {c w : ℂ} (hf : (quadraticMap c)^[p] w = w) (j : ℕ) :
    value p (c,(quadraticMap c)^[j] w) = value p (c,w) := by
  -- BEGIN PROOF
  have hper : IsPeriodicPt (quadraticMap c) p w := hf
  simpa only [Dynamics.periodicMultiplier_def, value] using
    Dynamics.periodicMultiplier_iterate_eq hper (fun _ _ ↦ differentiableAt_quadraticMap c _) j
  -- END PROOF

end LeanLibrary.ClosedComponents
