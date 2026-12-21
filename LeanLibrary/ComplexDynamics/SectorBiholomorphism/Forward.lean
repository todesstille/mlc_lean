module

public import LeanLibrary.ComplexDynamics.SectorBiholomorphism.Defs

public section

namespace LeanLibrary.SectorBiholomorphism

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

theorem sector_forward {g : ℂ → ℂ} {c x u v : ℂ} {d : ℝ} (h : LandingPair c g x u v)
    (hd : angularWidth u v d) (hs : d < 1/2) :
    MapsTo (quadraticMap c) (raySector g x u v) (raySector g (quadraticMap c x) (u^2) (v^2)) := by
  -- BEGIN PROOF
  intro y hy
  obtain ⟨hn, he⟩ := opposite_side h hd hs hy
  have k := next_pair h
  refine ⟨(double_domain h k y).mpr ⟨hy.1, hn⟩, ?_⟩
  change separation g (u^2) (v^2) (quadraticMap c x) (quadraticMap c y) < 0
  rw [double_separation h k hy.1 hn, negative_branch hd hy (sector_options h hd hy.1), he]
  have hb := mul_lt_mul_of_pos_left hs Real.two_pi_pos
  linarith
  -- END PROOF

end LeanLibrary.SectorBiholomorphism
