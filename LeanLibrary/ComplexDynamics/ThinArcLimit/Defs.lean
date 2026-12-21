module

public import LeanLibrary.ComplexDynamics.InverseArc.Result

@[expose] public section
noncomputable section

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

structure ThinArcs (c x y : ℂ) (ε : ℝ) (S : ℕ → Set ℂ) (b d : ℕ → ℂ) : Prop where
  positive : 0 < ε
  start : x ∈ juliaBoundary c
  finish : y ∈ juliaBoundary c
  gap : ε ≤ dist x y
  connected : ∀ i, IsPreconnected (S i)
  left : ∀ i, b i ∈ S i
  right : ∀ i, d i ∈ S i
  left_limit : Tendsto b atTop (𝓝 x)
  right_limit : Tendsto d atTop (𝓝 y)
  narrow : ∀ k : ℕ, ∀ᶠ i in atTop, ∀ z ∈ S i, ∀ w ∈ S i,
    dist ((quadraticMap c)^[k] z) ((quadraticMap c)^[k] w) ≤ 2*ε

end LeanLibrary.ThinArcLimit
