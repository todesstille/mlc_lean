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

theorem extend_rational (hr : ∀ θ : ℚ, unitTurn θ ∈ closure rotations) (t : ℝ) :
    unitTurn t ∈ closure rotations := by
  -- BEGIN PROOF
  have hcont : Continuous unitTurn := by
    change Continuous (Complex.exp ∘ fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hsub : range ((↑) : ℚ → ℝ) ⊆ unitTurn ⁻¹' closure rotations := by
    rintro _ ⟨q, rfl⟩
    exact hr q
  have ht : t ∈ closure (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast t
  exact closure_minimal hsub (isClosed_closure.preimage hcont) ht
  -- END PROOF

end LeanLibrary.HyperbolicBoundary
