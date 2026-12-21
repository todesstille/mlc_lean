module

public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.GermTransfer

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

structure GermData (c : ℂ) (U : Set ℂ) (H : ℂ → ℂ) : Prop where
  openSet : IsOpen U
  contains : filled c ⊆ U
  continuous : ContinuousOn H U
  inside : H 0 ∈ filled c
  preserves : MapsTo H (U ∩ outside c) (outside c)
  commutes : ∀ w ∈ U, H (quadraticMap c w) = quadraticMap c (H w)
  direct : ∃ A : ℂ → ℂ, ContinuousOn A (U ∩ puncturedPlane) ∧
    ∀ w ∈ U ∩ puncturedPlane, Complex.exp (A w) = (H w - H 0) / w

def transport (g H : ℂ → ℂ) (z : ℂ) := diskCoord g (H (externalPoint g z))
def HasRatio (j : ℂ → ℂ) (V : Set ℂ) : Prop :=
  ∃ L : ℂ → ℂ, ContinuousOn L V ∧ ∀ z ∈ V, Complex.exp (L z) = j z / z

end LeanLibrary.GermTransfer
