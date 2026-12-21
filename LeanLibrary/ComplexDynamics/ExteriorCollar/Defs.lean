module

public import LeanLibrary.ComplexDynamics.GermTransfer.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorCollar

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

def depth (z : ℂ) : ℝ := - Real.log ‖z‖
def collar (T : ℝ) : Set ℂ := {z | z ∈ puncturedBall ∧ depth z < T}

structure CollarMap (T : ℝ) (j : ℂ → ℂ) : Prop where
  positive : 0 < T
  continuous : ContinuousOn j (collar T)
  maps : MapsTo j (collar T) puncturedBall
  ratio : HasRatio j (collar T)
  squares : ∀ z ∈ collar T, j (z^2) = j z ^ 2

end LeanLibrary.ExteriorCollar
