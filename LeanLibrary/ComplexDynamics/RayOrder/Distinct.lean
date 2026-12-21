module

public import LeanLibrary.ComplexDynamics.RayOrder.Defs

public section

namespace LeanLibrary.RayOrder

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
open LeanLibrary.SectorBound
open LeanLibrary.TurnFactorization
open LeanLibrary.SectorDoubling
open LeanLibrary.OrientedSectors
open LeanLibrary.SmallSectorOpposite
open LeanLibrary.ExternalCoordinate
open LeanLibrary.SectorBiholomorphism

theorem width_distinct {u v : ℂ} {d : ℝ} (hv : ‖v‖ = 1) (hd : angularWidth u v d) : u ≠ v := by
  -- BEGIN PROOF
  intro he
  have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have he' := hd.2.2.symm
  rw [he, div_self hv₀, direction, Complex.ofReal_neg, neg_neg] at he'
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hcast : d = (n : ℝ) := by
    simpa using congrArg Complex.re (mul_right_cancel₀ hne hn)
  have hn₀ : 0 < n := by exact_mod_cast (hcast ▸ hd.1)
  have hn₁ : n < 1 := by exact_mod_cast (hcast ▸ hd.2.1)
  omega
  -- END PROOF

end LeanLibrary.RayOrder
