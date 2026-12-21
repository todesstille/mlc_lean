module

public import LeanLibrary.ComplexDynamics.OrientedSectors.Defs

public section

namespace LeanLibrary.OrientedSectors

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

theorem width_congruence {g : ℂ → ℂ} {x u v y : ℂ} {d : ℝ} (hd : angularWidth u v d)
    (he : Complex.exp (rayLog g u x y 1 - rayLog g v x y 1) = u/v) :
    ∃ n : ℤ, separation g u v x y = 2*Real.pi*d + (n:ℝ)*(2*Real.pi) := by
  -- BEGIN PROOF
  have he' := he.trans hd.2.2
  rw [direction, Complex.ofReal_neg, neg_neg] at he'
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he'
  refine ⟨n, ?_⟩
  have him := congrArg Complex.im hn
  simp [separation, LeanLibrary.RayReciprocity.turn, ← mul_assoc, Complex.mul_re,
    Complex.mul_I_im] at him ⊢
  linear_combination him
  -- END PROOF

end LeanLibrary.OrientedSectors
