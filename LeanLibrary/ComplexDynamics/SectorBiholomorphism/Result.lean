module

public import LeanLibrary.ComplexDynamics.SectorBiholomorphism.Forward
public import LeanLibrary.ComplexDynamics.SectorBiholomorphism.Excluded
public import LeanLibrary.ComplexDynamics.SectorBiholomorphism.Backward
public import LeanLibrary.ComplexDynamics.SectorBiholomorphism.Inverse
public import LeanLibrary.ComplexDynamics.SectorBiholomorphism.Injective
public import LeanLibrary.ComplexDynamics.SectorBiholomorphism.Analytic

public section
noncomputable section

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

theorem small_sector_map {g : ℂ → ℂ} {c x u v : ℂ} {d : ℝ}
    (h : LandingPair c g x u v) (hd : angularWidth u v d) (hs : d < 1/2) :
    ConformalStep c (raySector g x u v) (raySector g (quadraticMap c x) (u^2) (v^2)) := by
  obtain ⟨hi,hn⟩ := no_antipodes c (sector_antipode h hd hs)
  have he : BijOn (quadraticMap c) (raySector g x u v) (raySector g (quadraticMap c x) (u^2) (v^2)) :=
    ⟨sector_forward h hd hs,hi,sector_onto (fun _ hy => sector_preimages h hy)⟩
  have ho := sector_is_open h
  exact ⟨ho,sector_is_open (next_pair h),he,hn,inverse_branch_regular ho he hn⟩

end LeanLibrary.SectorBiholomorphism
