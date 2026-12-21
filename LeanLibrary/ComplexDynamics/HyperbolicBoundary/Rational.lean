module

public import LeanLibrary.ComplexDynamics.HyperbolicBoundary.Defs

public section

namespace LeanLibrary.HyperbolicBoundary

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization
open LeanLibrary.RationalAttachments LeanLibrary.InteriorPeriods

theorem rational_limit (h1 : (1 : ℂ) ∈ closure rotations) (θ : ℚ) :
    unitTurn θ ∈ closure rotations := by
  -- BEGIN PROOF
  have he : unitTurn (θ : ℝ) = rotation θ := by simp [unitTurn, rotation]
  rw [he]
  have hr := angle_order θ
  by_cases hk : 1 < θ.den
  · exact subset_closure (show rotation θ ∈ rotations from ⟨θ.den, hk, hr⟩)
  · have hden : θ.den = 1 := by have := θ.den_pos; omega
    rw [hden] at hr
    rw [IsPrimitiveRoot.one_right_iff.mp hr]
    exact h1
  -- END PROOF

end LeanLibrary.HyperbolicBoundary
