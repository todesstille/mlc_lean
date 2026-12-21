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

theorem positive_options {a b : ℝ} (ha : |a| < 2*Real.pi) (hb : 0 < b) (hu : b < 2*Real.pi)
    (he : ∃ n : ℤ, a = b + (n:ℝ)*(2*Real.pi)) :
    a = b ∨ a = b - 2*Real.pi := by
  -- BEGIN PROOF
  obtain ⟨n, hn⟩ := he
  obtain ⟨hal, hau⟩ := abs_lt.mp ha
  have hpi : 0 < 2 * Real.pi := by positivity
  have hhi : n ≤ 0 := by
    by_contra! h
    have hr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    have hm := mul_le_mul_of_nonneg_right hr hpi.le
    linarith
  have hlo : -1 ≤ n := by
    by_contra! h
    have hr : (-2 : ℝ) ≥ (n : ℝ) := by exact_mod_cast (show n ≤ (-2 : ℤ) by omega)
    have hm := mul_le_mul_of_nonneg_right hr hpi.le
    linarith
  have hvals : n = 0 ∨ n = -1 := by omega
  rcases hvals with rfl | rfl
  · exact Or.inl (by simpa using hn)
  · exact Or.inr (by simpa [sub_eq_add_neg] using hn)
  -- END PROOF

end LeanLibrary.SectorBound
