module

public import LeanLibrary.ComplexDynamics.RepellingPath.Defs

public section

namespace LeanLibrary.RepellingPath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents

theorem radial_expands {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    1 < ‖(1+(t:ℂ))^q‖ := by
  -- BEGIN PROOF
  have h : (1 : ℝ) < 1 + t := by linarith
  rw [norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans h)]
  exact one_lt_pow₀ h hq.ne'
  -- END PROOF

end LeanLibrary.RepellingPath
