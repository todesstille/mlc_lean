module

public import LeanLibrary.ComplexDynamics.SectorPartition.Defs

public section

namespace LeanLibrary.SectorPartition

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
open LeanLibrary.RayOrder
open LeanLibrary.ExteriorSector
open LeanLibrary.SectorCoordinates
open LeanLibrary.SectorComponents
open LeanLibrary.SectorFrontier

theorem one_indicator {p : ℕ} {d f : ℕ → ℝ} {P : ℕ → Prop} [DecidablePred P]
    (hd : ∑ i ∈ Finset.range p, d i = 1) (hs : ∑ i ∈ Finset.range p, f i = 0)
    (he : ∀ i < p, f i = 2*Real.pi*(d i - if P i then 1 else 0)) :
    ((Finset.range p).filter P).card = 1 := by
  -- BEGIN PROOF
  have hi : (∑ i ∈ Finset.range p, (if P i then 1 else 0 : ℝ)) =
      (((Finset.range p).filter P).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  have hh : (∑ i ∈ Finset.range p, f i) =
      ∑ i ∈ Finset.range p, 2 * Real.pi * (d i - if P i then 1 else 0) :=
    Finset.sum_congr rfl fun i h => he i (Finset.mem_range.mp h)
  rw [hs, ← Finset.mul_sum, Finset.sum_sub_distrib, hd, hi] at hh
  have hn : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hc := (mul_eq_zero.mp hh.symm).resolve_left hn
  have hc' : (((Finset.range p).filter P).card : ℝ) = 1 := (sub_eq_zero.mp hc).symm
  exact_mod_cast hc'
  -- END PROOF

end LeanLibrary.SectorPartition
