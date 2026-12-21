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

theorem separation_congruence {g : ℂ → ℂ} {u v x y z : ℂ}
    (hy : Complex.exp (rayLog g u x y 1 - rayLog g v x y 1) = u/v)
    (hz : Complex.exp (rayLog g u x z 1 - rayLog g v x z 1) = u/v) :
    ∃ n : ℤ, separation g u v x y = separation g u v x z + (n:ℝ)*(2*Real.pi) := by
  -- BEGIN PROOF
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hy.trans hz.symm)
  refine ⟨n, ?_⟩
  simpa [separation, LeanLibrary.RayReciprocity.turn, ← mul_assoc, Complex.mul_re,
    Complex.mul_I_im] using congrArg Complex.im hn
  -- END PROOF

end LeanLibrary.SectorBound
