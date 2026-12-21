module

public import LeanLibrary.ComplexDynamics.ExteriorCluster.Defs

public section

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

theorem approach_subseq {a : ℕ → ℂ} {s : ℕ → ℕ} (ha : Approach a) (hs : StrictMono s) :
    Approach (fun n => a (s n)) := by
  -- BEGIN PROOF
  exact ⟨fun n ↦ ha.domain (s n), ha.limit.comp hs.tendsto_atTop⟩
  -- END PROOF

end LeanLibrary.ExteriorCluster
