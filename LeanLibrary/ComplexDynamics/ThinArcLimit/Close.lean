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

theorem limit_close {c x y : ℂ} {ε : ℝ} {S : ℕ → Set ℂ} {b d : ℕ → ℂ}
    (h : ThinArcs c x y ε S b d) (k : ℕ) :
    dist ((quadraticMap c)^[k] x) ((quadraticMap c)^[k] y) ≤ 2*ε := by
  -- BEGIN PROOF
  have hf := (continuous_quadraticMap c).iterate k
  have hb := (hf.tendsto x).comp h.left_limit
  have hd := (hf.tendsto y).comp h.right_limit
  exact le_of_tendsto (hb.dist hd) ((h.narrow k).mono fun i hi =>
    hi (b i) (h.left i) (d i) (h.right i))
  -- END PROOF

end LeanLibrary.ThinArcLimit
