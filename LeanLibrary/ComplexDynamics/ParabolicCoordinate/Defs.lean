module

public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Result
public import PaperLib.Dynamics.LocalHolomorphicDynamics.AbelFatou

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicCoordinate

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics

def rightPlane (R : ℝ) : Set ℂ := {w | R < w.re}
def attracting (h : ℂ → ℂ) (R : ℝ) := (transit h) ⁻¹' rightPlane R

structure Straight (h : ℂ → ℂ) (R : ℝ) (Φ : ℂ → ℂ) : Prop where
  large : outerRadius < R
  abel : IsAbelFatouCoordOn (infinityMap h) Φ (rightPlane R)
  chord : ∀ u ∈ rightPlane R, ∀ v ∈ rightPlane R,
    ‖(Φ u - Φ v) - (u - v)‖ ≤ (1/2 : ℝ) * ‖u-v‖
  derivative : ∀ w ∈ rightPlane R, ‖deriv Φ w - 1‖ ≤ 1/2

end LeanLibrary.ParabolicCoordinate
