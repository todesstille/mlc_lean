module

public import LeanLibrary.ComplexDynamics.RationalAttachments.Defs

public section

namespace LeanLibrary.RationalAttachments

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

theorem different_angles {n : ℕ} {a : ℂ} {F : ℂ → ℂ} {θ φ : ℚ}
    (hn : 0 < n) (h : Extends n a F) (hne : rotation θ ≠ rotation φ) :
    F (rotation θ) ≠ F (rotation φ) := by
  -- BEGIN PROOF
  have hmem (t : ℚ) : rotation t ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact (Complex.isPrimitiveRoot_exp_rat t).norm'_eq_one t.den_nz
  intro heq
  exact hne (circle_inj hn h (hmem θ) (hmem φ) heq)
  -- END PROOF

end LeanLibrary.RationalAttachments
