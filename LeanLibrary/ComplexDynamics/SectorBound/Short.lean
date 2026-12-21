module

public import LeanLibrary.ComplexDynamics.SectorBound.Defs

public section

namespace LeanLibrary.SectorBound

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.ExternalInfinity LeanLibrary.ExteriorCollar LeanLibrary.BoundaryParametrization
open LeanLibrary.SectorProbe

theorem short_unique {a b : ℝ} (ha : |a| < Real.pi) (hb : |b| < Real.pi)
    (he : ∃ n : ℤ, a = b + (n:ℝ)*(2*Real.pi)) : a = b := by
  -- BEGIN PROOF
  obtain ⟨n, hn⟩ := he
  rw [abs_lt] at ha hb
  have ha' : 0 ≤ a + Real.pi ∧ a + Real.pi < 2 * Real.pi :=
    ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hb' : 0 ≤ b + Real.pi ∧ b + Real.pi < 2 * Real.pi :=
    ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have he' : a + Real.pi = (b + Real.pi) + (n : ℝ) * (2 * Real.pi) := by
    linarith only [hn]
  exact add_right_cancel (LeanLibrary.CyclicOrder.mod_unique ha' hb' he')
  -- END PROOF

end LeanLibrary.SectorBound
