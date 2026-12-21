module

public import LeanLibrary.ComplexDynamics.SectorExterior.Plane
public import LeanLibrary.ComplexDynamics.SectorExterior.Widen
public import LeanLibrary.ComplexDynamics.SectorExterior.Outside
public import LeanLibrary.ComplexDynamics.SectorExterior.Filled
public import LeanLibrary.ComplexDynamics.SectorExterior.Connected
public import LeanLibrary.ComplexDynamics.SectorExterior.Other

public section
noncomputable section

namespace LeanLibrary.SectorExterior

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer

variable {g : ℂ → ℂ} {c u v x y : ℂ}

theorem filled_off_pair (h : RayEnd c g u x) (k : RayEnd c g v x)
    (hy : y ∈ filled c) (hn : y ≠ x) : y ∈ offPair g u v x :=
  ⟨filled_off_ray h hy hn,filled_off_ray k hy hn⟩

theorem external_representative (h : RayEnd c g u x) (k : RayEnd c g v x)
    (hy : y ∈ offPair g u v x) :
    ∃ z ∈ outside c, z ∈ offPair g u v x ∧ separation g u v x z = separation g u v x y := by
  obtain ⟨ho,he⟩ := exterior_open_point h
  apply external_witness (punctured_plane x) ho he _ (fun _ hz => local_separation h k hz)
    hy (off_endpoint h hy.1 y).1.symm
  intro z hn hd
  exact filled_off_pair h k (by by_contra ht; exact hd (outside_iff.mpr ht)) hn

end LeanLibrary.SectorExterior
