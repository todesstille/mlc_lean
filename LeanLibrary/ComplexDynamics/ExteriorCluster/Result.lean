module

public import LeanLibrary.ComplexDynamics.ExteriorCluster.HalfPlane
public import LeanLibrary.ComplexDynamics.ExteriorCluster.Select
public import LeanLibrary.ComplexDynamics.ExteriorCluster.Subsequence
public import LeanLibrary.ComplexDynamics.ExteriorCluster.Boundary
public import LeanLibrary.ComplexDynamics.ExteriorCluster.Depth
public import LeanLibrary.ComplexDynamics.ExteriorCluster.Interior
public import LeanLibrary.ComplexDynamics.ExteriorCluster.Constant
public import LeanLibrary.ComplexDynamics.ExteriorCluster.Moving

public section
noncomputable section

namespace LeanLibrary.ExteriorCluster

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling

variable {g f : ℂ → ℂ} {a b : ℕ → ℂ} {s : ℕ → ℕ} {c w : ℂ}

theorem cluster_range (h : ExternalSeries c g) (ha : Approach a) (hf : Cluster g a s f) :
    MapsTo f rightPlane (juliaBoundary c) := by
  intro u hu
  obtain ⟨ho,ht⟩ := rescale_to_boundary h (approach_subseq ha hf.increasing) hu
  exact boundary_of_sequence ho (hf.limit.tendsto_at hu) ht

theorem cluster_constant (h : ExternalSeries c g) (ha : Approach a) (hf : Cluster g a s f) :
    ∀ u ∈ rightPlane, f u = f 1 :=
  constant_on_boundary hf.analytic right_properties.1 right_properties.2.1
    right_properties.2.2 (cluster_range h ha hf) (empty_interior c)

theorem moving_cluster_limit (h : ExternalSeries c g) (ha : Approach a) (hf : Cluster g a s f)
    (hw : w ∈ rightPlane) (hb : Tendsto b atTop (𝓝 w)) :
    Tendsto (fun n => rescale g (a (s n)) (b (s n))) atTop (𝓝 (f 1)) := by
  rw [← cluster_constant h ha hf w hw]
  exact moving_argument hf hw right_properties.1 hb

end LeanLibrary.ExteriorCluster
