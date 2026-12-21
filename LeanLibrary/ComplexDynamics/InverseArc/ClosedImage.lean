module

public import LeanLibrary.ComplexDynamics.InverseArc.Defs

public section

namespace LeanLibrary.InverseArc

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift
open LeanLibrary.ParabolicIsolation
open LeanLibrary.IsolatedParabolicCycle
open LeanLibrary.DiskRadical LeanLibrary.DiskOmission

theorem branch_closed {H : ℂ → ℂ} (ha : AnalyticOnNhd ℂ H unitBall) :
    IsClosed (H '' closedBall (0 : ℂ) (1/2)) := by
  -- BEGIN PROOF
  have hs : closedBall (0 : ℂ) (1 / 2) ⊆ unitBall :=
    closedBall_subset_ball (by norm_num)
  exact ((isCompact_closedBall _ _).image_of_continuousOn (ha.continuousOn.mono hs)).isClosed
  -- END PROOF

end LeanLibrary.InverseArc
