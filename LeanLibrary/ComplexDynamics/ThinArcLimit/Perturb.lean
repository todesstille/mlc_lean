module

public import LeanLibrary.ComplexDynamics.ThinArcLimit.Defs

public section

namespace LeanLibrary.ThinArcLimit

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
open LeanLibrary.InverseArc

theorem near_free_disk {c z y : ℂ} {R : ℝ} (hf : freeDisk c z R) (hd : dist y z < R/2) :
    freeDisk c y (R/2) := by
  -- BEGIN PROOF
  intro n hn
  have ht := dist_triangle ((quadraticMap c)^[n] c) y z
  exact hf n (mem_ball.mpr (by linarith [mem_ball.mp hn]))
  -- END PROOF

end LeanLibrary.ThinArcLimit
