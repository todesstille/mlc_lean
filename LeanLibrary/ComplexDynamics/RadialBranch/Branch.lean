module

public import LeanLibrary.ComplexDynamics.RadialBranch.Defs

public section

namespace LeanLibrary.RadialBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots

theorem branch_parametrizes {p : ℕ} {c x l : ℂ} {g b : ℂ → ℂ}
    (h : Parametrizes c x p l g b) : Branch p c x l (fun w => c + g w) := by
  -- BEGIN PROOF
  exact ⟨analyticAt_const.fun_add h.param, by simp [h.base], exact_realizes h, exact_captures h⟩
  -- END PROOF

end LeanLibrary.RadialBranch
