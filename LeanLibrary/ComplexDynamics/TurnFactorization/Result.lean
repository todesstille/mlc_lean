module

public import LeanLibrary.ComplexDynamics.TurnFactorization.Radius
public import LeanLibrary.ComplexDynamics.TurnFactorization.Interior
public import LeanLibrary.ComplexDynamics.TurnFactorization.End
public import LeanLibrary.ComplexDynamics.TurnFactorization.Onto
public import LeanLibrary.ComplexDynamics.TurnFactorization.Avoid
public import LeanLibrary.ComplexDynamics.TurnFactorization.Reparam

public section
noncomputable section

namespace LeanLibrary.TurnFactorization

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

variable {g : ℂ → ℂ} {c x u y : ℂ}

theorem difference_factor (h : RayEnd c g u x) (k : RayEnd c g (u^2) (quadraticMap c x))
    (y : ℂ) (s : unitInterval) :
    rayDifference g (u^2) (quadraticMap c x) (quadraticMap c y) (s*s) =
      rayDifference g u x y s * rayDifference g u x (-y) s := by
  by_cases hs : s = 1
  · subst s
    simpa only [one_mul] using end_factor h k y
  obtain ⟨he,ht⟩ := radius_square u s
  exact interior_factor h k y hs (ht hs) he

theorem off_doubled (h : RayEnd c g u x) (k : RayEnd c g (u^2) (quadraticMap c x))
    (y : ℂ) :
    quadraticMap c y ∈ offRay g (u^2) (quadraticMap c x) ↔ y ∈ offRay g u x ∧ -y ∈ offRay g u x :=
  lift_avoidance (difference_factor h k y) square_interval_onto

theorem turn_doubled (h : RayEnd c g u x) (k : RayEnd c g (u^2) (quadraticMap c x))
    (hy : y ∈ offRay g u x) (hn : -y ∈ offRay g u x) :
    turn g (u^2) (quadraticMap c x) (quadraticMap c y) = turn g u x y + turn g u x (-y) := by
  have hd := (off_doubled h k y).mpr ⟨hy,hn⟩
  have he := log_product_endpoint (difference_factor h k y)
    (log_off h hy) (log_off h hn) (log_off k hd)
  exact congrArg Complex.im he

end LeanLibrary.TurnFactorization
